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

import all RamseyC11.EightEdgeEars.Part11Segment004


section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys174 : List Nat := [17901563167311, 17901563167319, 17901563167575]

private def localRows174 : List LiftReceipt := [liftRows89[6]'(by decide), liftRows89[5]'(by decide), liftRows89[7]'(by decide)]

private theorem alignedRows174 :
    localRows174.map (fun row => row.record.core) = localKeys174 := by rfl

private def localPlan174 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[52]'(by decide), batch0[55]'(by decide), batch0[60]'(by decide), batch0[61]'(by decide), batch1[0]'(by decide), batch1[11]'(by decide),
  batch1[20]'(by decide), batch1[23]'(by decide), batch1[46]'(by decide), batch1[47]'(by decide), batch2[58]'(by decide), batch2[59]'(by decide),
  batch3[56]'(by decide), batch3[57]'(by decide), batch3[58]'(by decide), batch3[62]'(by decide), batch3[63]'(by decide), batch4[2]'(by decide),
  batch4[30]'(by decide), batch4[31]'(by decide), batch5[15]'(by decide), batch5[29]'(by decide), batch5[30]'(by decide), batch6[48]'(by decide),
  batch6[49]'(by decide), batch7[34]'(by decide), batch8[34]'(by decide), batch8[35]'(by decide), batch8[60]'(by decide), batch8[61]'(by decide),
  batch9[33]'(by decide), batch15[17]'(by decide), batch15[18]'(by decide), batch15[20]'(by decide), batch16[13]'(by decide), batch16[14]'(by decide),
  batch18[6]'(by decide), batch18[7]'(by decide), batch19[28]'(by decide), batch19[29]'(by decide), batch20[4]'(by decide), batch27[28]'(by decide),
  batch27[29]'(by decide), batch30[53]'(by decide), batch30[54]'(by decide), batch33[58]'(by decide), batch36[59]'(by decide), batch38[55]'(by decide),
  batch39[15]'(by decide), batch46[21]'(by decide), batch58[49]'(by decide)
]
  ears := #[]
  accepted := localKeys174.contains
  exactCore := true

private def localIndex174 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17905858134543, 3, [3, 8, 9], 24⟩, ⟨17910153101839, 3, [2, 6, 9], 20⟩, ⟨17918743036431, 3, [8, 9], 22⟩, ⟨17918743036439, 3, [0, 3, 7, 9], 21⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨18451318981135, 3, [1, 4, 8], 24⟩,
  ⟨20100586422799, 3, [6, 8, 9], 21⟩, ⟨22299609678351, 3, [2, 3, 8], 24⟩, ⟨17901558981303, 2, [0, 3, 4, 5, 6], 28⟩, ⟨17901558981335, 3, [1, 4, 9], 33⟩, ⟨17901559235255, 2, [0, 1, 3, 5, 9], 27⟩, ⟨17901559235159, 3, [0, 3, 5, 9], 44⟩,
  ⟨17901563167327, 3, [1, 8, 9], 33⟩, ⟨17901563167343, 2, [0, 1, 3, 8, 9], 29⟩, ⟨17901563167351, 3, [0, 3, 8, 9], 19⟩, ⟨17901563167439, 2, [1, 2, 3, 6, 9], 30⟩, ⟨17901563167447, 3, [0, 3, 5, 6], 19⟩, ⟨17901563167567, 3, [1, 3, 8, 9], 31⟩,
  ⟨17901563175503, 3, [1, 3, 4, 8], 40⟩, ⟨17901563175511, 2, [4, 6, 8, 9], 28⟩, ⟨17901563429455, 2, [1, 3, 5, 9], 27⟩, ⟨17901563691599, 2, [1, 2, 5, 6, 9], 26⟩, ⟨17901563691607, 3, [0, 1, 3, 5], 31⟩, ⟨17901575750327, 2, [0, 3, 4, 5, 8], 25⟩,
  ⟨17901575750231, 3, [3, 5, 8], 26⟩, ⟨17901579944527, 3, [6, 8, 9], 32⟩, ⟨17901596721743, 3, [0, 1, 3, 8], 26⟩, ⟨17901596721751, 3, [0, 3, 5, 6], 15⟩, ⟨17901626081975, 2, [0, 3, 4, 5, 6], 23⟩, ⟨17901626081879, 2, [0, 1, 3, 5, 6], 23⟩,
  ⟨17901630276175, 3, [1, 6, 8, 9], 22⟩, ⟨17903706456759, 2, [0, 3, 4, 5, 9], 22⟩, ⟨17903706456791, 2, [0, 2, 3, 7, 9], 22⟩, ⟨17903706456887, 3, [0, 3, 4, 9], 29⟩, ⟨17903710650959, 2, [0, 3, 5, 9], 22⟩, ⟨17903710650967, 2, [0, 3, 7, 9], 22⟩,
  ⟨17905858134615, 3, [0, 3, 5], 23⟩, ⟨17905858134807, 3, [0, 3, 5, 9], 41⟩, ⟨17910148907703, 3, [0, 1, 3, 9], 29⟩, ⟨17910148907735, 3, [0, 2, 3, 9], 29⟩, ⟨17910153101911, 3, [0, 3, 9], 31⟩, ⟨18451314786999, 3, [1, 3, 8], 23⟩,
  ⟨18451314786903, 3, [2, 3, 8], 28⟩, ⟨19001074795087, 3, [3, 5, 8], 28⟩, ⟨19001074795095, 3, [0, 3, 5, 6], 30⟩, ⟨20100586422871, 2, [0, 2, 3, 8, 9], 16⟩, ⟨22299609678423, 3, [0, 3, 9], 23⟩, ⟨26697651995223, 2, [0, 2, 3, 8, 9], 14⟩,
  ⟨26697656189519, 2, [1, 2, 6, 8, 9], 14⟩, ⟨17901579944759, 3, [6, 8, 9], 28⟩, ⟨17905858134583, 3, [0, 3, 8, 9], 39⟩
]

private theorem localIndexSound174 : checkSeedIndex localPlan174 localIndex174 = true :=
  index_of_summary_map localPlan174 (by decide +kernel)

private def localTags174 : Array Nat :=
  #[
  2490341791983227017628437837893518433516408450903965703, 396730838143988589794998001124265824751227413854353883167, 3160818821779622329172014361190685103663987465070055469, 396156088101325581678714824126624025814312325771401035810,
  2394559359065967566777466422954697541049170324380389412, 2496334040286843852715690202576168725961463222889283610, 395102544184898871844948114855782938100043927743327371295, 2490341791983227017628437837893517659910318611175444504,
  392995381724629623033652448449271778832439756899963895839, 394719407146123058737889269555802331276880713285538353158, 1819864762097626364784643439009217388868922613548978197, 4118643150060188369397556847851211903877053527262560280,
  2496334040286843852715690202610094392398156348112437295, 396730838234886427224208821049165412430542135352730058783, 394144699395506179489641810780132534063656583071273848877, 393659849059247292962248508076303241148526247096561565709,
  3735507572652208823695905105198400720715099537081045034, 393378467702193367522187668282499620439444419213181976616, 1819864762097626364784643439009141757217938924846190611, 395389888560379752982008413623613116320845447525431836696,
  395773016829298323633171962871102002494981868265575944221, 2490341791983227017628437842850189207322077138526212128, 395006757367588203787124311430741623469922125467380351007, 395964527620196682156963132127299067800690750598714163226,
  103858229110670502498649852174684689798595648360498
]

private theorem localCoverage174 :
    indexedCliqueCoverage localPlan174 localIndex174 17901563167303 34976323888127 localTags174 = true := by decide +kernel

theorem localCovered174 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901563167303 x) (upper : packedSubset x 34976323888127)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan174 localIndex174 localIndexSound174
    localCoverage174 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows174 kept (equal rfl ▸ correct) noClique

private def localKeys175 : List Nat := []

private def localRows175 : List LiftReceipt := []

private theorem alignedRows175 :
    localRows175.map (fun row => row.record.core) = localKeys175 := by rfl

private def localPlan175 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  
]
  ears := #[]
  accepted := localKeys175.contains
  exactCore := true

private def localIndex175 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound175 : checkSeedIndex localPlan175 localIndex175 = true :=
  index_of_summary_map localPlan175 (by decide +kernel)

private def localTags175 : Array Nat :=
  #[
  46
]

private theorem localCoverage175 :
    indexedCliqueCoverage localPlan175 localIndex175 17901563171335 34976323891751 localTags175 = true := by decide +kernel

theorem localCovered175 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901563171335 x) (upper : packedSubset x 34976323891751)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan175 localIndex175 localIndexSound175
    localCoverage175 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows175 kept (equal rfl ▸ correct) noClique

private def localKeys176 : List Nat := [17901563171351, 17901579948567, 17901596725783, 17901630280215, 17901647057431, 17903710654999, 17903727432215, 17903744209431, 17905858138647, 17910153105943, 17910186660375, 17912300589591, 17912334144023, 19001074799127, 19001108353559, 19003222282775, 19003255837207, 19009664733719, 19009698288151, 19011812217367, 19011845771799, 20100586426903, 20100653535767, 21200098054679, 22299609682455, 22299643236887, 22301757166103, 22301790720535, 22308199617047, 22308233171479, 22310347100695, 22310380655127, 23399121310231, 23399154864663, 23401268793879, 23401302348311, 23407711244823, 23407744799255, 23409858728471, 23409892282903, 26697656193559]

private def localRows176 : List LiftReceipt := [liftRows89[8]'(by decide), liftRows90[14]'(by decide), liftRows89[30]'(by decide), liftRows89[28]'(by decide), liftRows90[16]'(by decide), liftRows89[20]'(by decide), liftRows90[15]'(by decide), liftRows90[6]'(by decide), liftRows89[19]'(by decide), liftRows89[15]'(by decide), liftRows90[2]'(by decide), liftRows89[24]'(by decide), liftRows90[10]'(by decide), liftRows89[12]'(by decide), liftRows90[0]'(by decide), liftRows89[22]'(by decide), liftRows90[8]'(by decide), liftRows89[17]'(by decide), liftRows90[4]'(by decide), liftRows89[26]'(by decide), liftRows90[12]'(by decide), liftRows89[11]'(by decide), liftRows89[29]'(by decide), liftRows89[14]'(by decide), liftRows89[10]'(by decide), liftRows89[31]'(by decide), liftRows89[21]'(by decide), liftRows90[7]'(by decide), liftRows89[16]'(by decide), liftRows90[3]'(by decide), liftRows89[25]'(by decide), liftRows90[11]'(by decide), liftRows89[13]'(by decide), liftRows90[1]'(by decide), liftRows89[23]'(by decide), liftRows90[9]'(by decide), liftRows89[18]'(by decide), liftRows90[5]'(by decide), liftRows89[27]'(by decide), liftRows90[13]'(by decide), liftRows89[9]'(by decide)]

private theorem alignedRows176 :
    localRows176.map (fun row => row.record.core) = localKeys176 := by rfl

private def localPlan176 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[61]'(by decide), batch1[0]'(by decide), batch1[24]'(by decide), batch1[31]'(by decide), batch1[32]'(by decide), batch1[33]'(by decide),
  batch5[36]'(by decide), batch8[54]'(by decide), batch10[2]'(by decide), batch17[6]'(by decide), batch18[27]'(by decide), batch18[40]'(by decide),
  batch18[51]'(by decide), batch19[18]'(by decide), batch20[24]'(by decide), batch20[40]'(by decide), batch21[14]'(by decide), batch28[9]'(by decide),
  batch31[14]'(by decide), batch31[31]'(by decide), batch32[27]'(by decide), batch34[24]'(by decide), batch34[34]'(by decide), batch35[5]'(by decide),
  batch35[19]'(by decide), batch35[40]'(by decide), batch37[10]'(by decide), batch37[16]'(by decide), batch37[48]'(by decide), batch39[28]'(by decide),
  batch39[35]'(by decide), batch40[40]'(by decide), batch40[51]'(by decide), batch40[54]'(by decide), batch40[61]'(by decide), batch40[63]'(by decide),
  batch78[55]'(by decide), batch84[57]'(by decide), batch86[22]'(by decide), batch98[18]'(by decide)
]
  ears := #[]
  accepted := localKeys176.contains
  exactCore := true

private def localIndex176 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17918743036439, 3, [0, 3, 7, 9], 21⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨22299672592919, 2, [0, 2, 6, 7, 8], 14⟩, ⟨26699799478807, 3, [0, 4, 8], 17⟩, ⟨26701946962455, 3, [0, 5, 8], 15⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩,
  ⟨17901563695639, 3, [0, 3, 5, 9], 31⟩, ⟨17901609308695, 3, [0, 6, 8, 9], 26⟩, ⟨17901659640343, 3, [0, 6, 8, 9], 30⟩, ⟨17903777759767, 3, [0, 6, 9], 24⟩, ⟨17905870721559, 2, [0, 1, 5, 6, 9], 21⟩, ⟨17905887498775, 2, [0, 3, 6, 7, 9], 21⟩,
  ⟨17905921053207, 3, [0, 6, 9], 35⟩, ⟨17908001427991, 3, [0, 7, 9], 23⟩, ⟨17910165688855, 3, [0, 4, 6, 9], 30⟩, ⟨17910220210711, 3, [0, 3, 4, 6], 30⟩, ⟨17914443878935, 3, [0, 7, 9], 21⟩, ⟨18451318985239, 3, [0, 6, 8], 35⟩,
  ⟨19001087382039, 3, [0, 8, 9], 26⟩, ⟨19001137713687, 3, [0, 6, 8], 24⟩, ⟨19005365572119, 3, [0, 5, 9], 19⟩, ⟨20100615782935, 3, [0, 2, 8, 9], 18⟩, ⟨20100666114583, 3, [6, 7, 8], 19⟩, ⟨20102729716247, 3, [0, 4, 6], 24⟩,
  ⟨20104877199895, 3, [7, 8, 9], 17⟩, ⟨20109176357399, 3, [0, 3, 4, 6], 26⟩, ⟨22299622265367, 3, [4, 8, 9], 16⟩, ⟨22299626455575, 2, [0, 2, 3, 4, 8], 15⟩, ⟨22303900455447, 2, [0, 5, 7, 8, 9], 15⟩, ⟨26697668776471, 3, [0, 6, 8], 15⟩,
  ⟨26697685553687, 3, [6, 8, 9], 16⟩, ⟨27797163627031, 3, [3, 6, 8], 15⟩, ⟨28896679445015, 3, [0, 3, 8], 15⟩, ⟨28896742359575, 3, [0, 2, 6, 8], 17⟩, ⟨31095702700567, 3, [0, 3, 8], 17⟩, ⟨31095732060695, 3, [0, 7, 8], 19⟩,
  ⟨20100603204119, 3, [6, 7, 8], 19⟩, ⟨24498632938007, 3, [4, 7, 8], 23⟩, ⟨26697723302423, 3, [0, 6, 8], 24⟩, ⟨27797163627031, 3, [0, 6, 8], 24⟩
]

private theorem localIndexSound176 : checkSeedIndex localPlan176 localIndex176 = true :=
  index_of_summary_map localPlan176 (by decide +kernel)

private def localTags176 : Array Nat :=
  #[
  4022860717232131899340382847367440085295850725666455571, 3933060301793420994333129796346199177988726412341608491, 395868797710238428664948409255980097487730491690746314794, 4501768587319325802921730030796993325401301891581743121,
  393953157913540367355337424519236030623872594855467749381, 394623629097151804978379103744408354313077147181380603904, 4118643150060188369397556847851211905025770388003557396, 4124572462336645334590571148994634568441491011229909039,
  4501768496800599000376152045404252391198760840357675055, 4501768587274724312524668784513997134267870290845044739, 3927078284404074068174510350564028969146444936061063173, 393953149144465030166966542378054971265937177073720950826,
  3927078284404074068174510350563953651092925233276850176, 4501768496800599021545470143166581702070240308496105514, 4022860717232131899340704756325437185698253532851539998, 392797832009724038896020415802655066451333696479959121963,
  3831295851486814617344305983854154204224048753592434731, 4118643150061575721688219789596429220530554400102023209, 3927078284404074089271135821864343491900834801132961839, 4501768496800599021555852756179588500711261638184599594,
  2969248110029145436667367571658567203558934778103926789, 395772997830355465590305293185939813725041371248802725920, 4022860717232131899340382847367515256927512382055452690, 3065036479850793341669915847725598210017202668370329643,
  394048934500274061914734528282998606216042378766831452193, 324998882931875231808705771081745
]

private theorem localCoverage176 :
    indexedCliqueCoverage localPlan176 localIndex176 17901563171351 34976323621399 localTags176 = true := by decide +kernel

theorem localCovered176 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901563171351 x) (upper : packedSubset x 34976323621399)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan176 localIndex176 localIndexSound176
    localCoverage176 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows176 kept (equal rfl ▸ correct) noClique

private def localKeys177 : List Nat := [17901563433495, 17901596987927, 17903710917143, 17903744471575, 17910153368087, 17910186922519, 17912300851735, 17912334406167, 19001075061271, 19001108615703, 19003222544919, 19003256099351, 19009664995863, 19009698550295, 19011812479511, 19011846033943, 22299609944599, 22299643499031, 22301757428247, 22301790982679, 22308199879191, 22308233433623, 22310347362839, 22310380917271, 23399121572375, 23399155126807, 23401269056023, 23401302610455, 23407711506967, 23407745061399, 23409858990615, 23409892545047]

private def localRows177 : List LiftReceipt := [liftRows90[17]'(by decide), liftRows91[1]'(by decide), liftRows90[25]'(by decide), liftRows91[9]'(by decide), liftRows90[21]'(by decide), liftRows91[5]'(by decide), liftRows90[29]'(by decide), liftRows91[13]'(by decide), liftRows90[19]'(by decide), liftRows91[3]'(by decide), liftRows90[27]'(by decide), liftRows91[11]'(by decide), liftRows90[23]'(by decide), liftRows91[7]'(by decide), liftRows90[31]'(by decide), liftRows91[15]'(by decide), liftRows90[18]'(by decide), liftRows91[2]'(by decide), liftRows90[26]'(by decide), liftRows91[10]'(by decide), liftRows90[22]'(by decide), liftRows91[6]'(by decide), liftRows90[30]'(by decide), liftRows91[14]'(by decide), liftRows90[20]'(by decide), liftRows91[4]'(by decide), liftRows90[28]'(by decide), liftRows91[12]'(by decide), liftRows90[24]'(by decide), liftRows91[8]'(by decide), liftRows91[0]'(by decide), liftRows91[16]'(by decide)]

private theorem alignedRows177 :
    localRows177.map (fun row => row.record.core) = localKeys177 := by rfl

private def localPlan177 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[34]'(by decide), batch0[61]'(by decide), batch1[0]'(by decide), batch1[31]'(by decide), batch1[33]'(by decide), batch3[54]'(by decide),
  batch17[60]'(by decide), batch21[45]'(by decide), batch27[63]'(by decide), batch33[52]'(by decide), batch39[9]'(by decide), batch39[22]'(by decide),
  batch46[30]'(by decide)
]
  ears := #[]
  accepted := localKeys177.contains
  exactCore := true

private def localIndex177 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17918743036439, 3, [0, 3, 7, 9], 21⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨26699799478807, 3, [0, 4, 8], 17⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17901559763479, 2, [0, 3, 4, 5, 9], 26⟩,
  ⟨17905854206487, 2, [0, 4, 5, 7, 9], 21⟩, ⟨17918739108375, 3, [0, 4, 7, 9], 31⟩, ⟨18451315053079, 2, [0, 1, 4, 5, 6], 18⟩, ⟨20100582494743, 2, [0, 1, 4, 8, 9], 16⟩, ⟨26697652261399, 3, [4, 8, 9], 15⟩, ⟨26697656451607, 3, [0, 4, 5, 8], 20⟩,
  ⟨17901580210711, 3, [4, 8, 9], 28⟩
]

private theorem localIndexSound177 : checkSeedIndex localPlan177 localIndex177 = true :=
  index_of_summary_map localPlan177 (by decide +kernel)

private def localTags177 : Array Nat :=
  #[
  4022860717232131899340382847367440085295850725666455571, 393372517837548747217904794987105735778936360324773642283, 4118643150060188369397556852764361551079521221444829227, 4124573923838282665493489352662542341696649932426182703,
  3927078284404074068174510355485565759438923187227983919, 4501768496800599021483160441703775885383159502487617578, 4022860717232131899340704835542719146218656654844170243, 392702051038419920842373018162719013030365859524530602027,
  3160818821779622329021435454641402749707866940359245867, 393186889591677277918645955496643433206283911623831126050, 3262540888071813708478022676487385382266918628225581097, 3933019379123154863492884148155321699838187809502920743,
  3070986252837959444214206174760443937673743616652804138, 393372517837550127743498225185892799146335795080855683105, 392516418498541346452501133905827159088670278809645813769, 393186879361165816602289181992839860398903060557998784546,
  392899533614725693276954326455128584111087438109067575337, 17613930106880
]

private theorem localCoverage177 :
    indexedCliqueCoverage localPlan177 localIndex177 17901563433495 34976323883543 localTags177 = true := by decide +kernel

theorem localCovered177 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901563433495 x) (upper : packedSubset x 34976323883543)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan177 localIndex177 localIndexSound177
    localCoverage177 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows177 kept (equal rfl ▸ correct) noClique

private def localKeys178 : List Nat := [17901563179543]

private def localRows178 : List LiftReceipt := [liftRows91[17]'(by decide)]

private theorem alignedRows178 :
    localRows178.map (fun row => row.record.core) = localKeys178 := by rfl

private def localPlan178 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[30]'(by decide), batch0[51]'(by decide), batch0[61]'(by decide), batch3[9]'(by decide), batch5[36]'(by decide), batch7[0]'(by decide),
  batch16[23]'(by decide), batch18[27]'(by decide), batch20[8]'(by decide), batch28[9]'(by decide), batch31[14]'(by decide), batch34[18]'(by decide),
  batch36[48]'(by decide), batch47[57]'(by decide), batch48[12]'(by decide), batch75[18]'(by decide), batch78[47]'(by decide), batch85[41]'(by decide),
  batch86[3]'(by decide)
]
  ears := #[]
  accepted := localKeys178.contains
  exactCore := true

private def localIndex178 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901592535575, 2, [0, 1, 3, 4, 6], 23⟩, ⟨17905853948439, 3, [0, 1, 4, 7], 22⟩, ⟨17918743036439, 3, [0, 3, 7, 9], 21⟩, ⟨17901559247383, 3, [0, 1, 4, 9], 33⟩, ⟨17901563695639, 3, [0, 3, 5, 9], 31⟩, ⟨17901575762455, 3, [0, 4, 9], 15⟩,
  ⟨17903710659095, 3, [0, 4, 9], 24⟩, ⟨17905870721559, 2, [0, 1, 5, 6, 9], 21⟩, ⟨17910153110039, 3, [0, 4, 6], 26⟩, ⟨18451318985239, 3, [0, 6, 8], 35⟩, ⟨19001087382039, 3, [0, 8, 9], 26⟩, ⟨20100599013911, 3, [0, 1, 4], 19⟩,
  ⟨22299605496343, 3, [0, 4, 7, 8], 20⟩, ⟨17901630288407, 3, [0, 4, 6], 24⟩, ⟨17901642871319, 3, [0, 1, 4, 6], 31⟩, ⟨19001070613015, 3, [0, 4, 8], 28⟩, ⟨20100586435095, 3, [0, 4, 6], 24⟩, ⟨26697656201751, 3, [0, 4, 8], 15⟩,
  ⟨26697672974871, 3, [0, 4, 6, 8], 22⟩
]

private theorem localIndexSound178 : checkSeedIndex localPlan178 localIndex178 = true :=
  index_of_summary_map localPlan178 (by decide +kernel)

private def localTags178 : Array Nat :=
  #[
  3927078284404074068174510350563953649944489787382759442, 392899532153224053564101123277338758568323155049059123242, 4022860717232131899340382847367440085295850725933322253, 393665787231142885944254212158441349351171058327605280811,
  17605339648000
]

private theorem localCoverage178 :
    indexedCliqueCoverage localPlan178 localIndex178 17901563179543 34976323891735 localTags178 = true := by decide +kernel

theorem localCovered178 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901563179543 x) (upper : packedSubset x 34976323891735)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan178 localIndex178 localIndexSound178
    localCoverage178 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows178 kept (equal rfl ▸ correct) noClique

private def localKeys179 : List Nat := [17901563171383, 17901563433527, 17901596725815, 17901596987959, 17903710655031, 17903710917175, 17903744209463, 17903744471607, 17910153105975, 17910153368119, 17910186660407, 17910186922551, 17912300589623, 17912300851767, 17912334144055, 17912334406199, 19001074799159, 19001075061303, 19001108353591, 19001108615735, 19003222282807, 19003222544951, 19003255837239, 19003256099383, 19009664733751, 19009664995895, 19009698288183, 19009698550327, 19011812217399, 19011812479543, 19011845771831, 19011846033975, 22299609682487, 22299609944631, 22299643236919, 22299643499063, 22301757166135, 22301757428279, 22301790720567, 22301790982711, 22308199617079, 22308199879223, 22308233171511, 22308233433655, 22310347100727, 22310347362871, 22310380655159, 22310380917303, 23399121310263, 23399121572407, 23399154864695, 23399155126839, 23401268793911, 23401269056055, 23401302348343, 23401302610487, 23407711244855, 23407711506999, 23407744799287, 23407745061431, 23409858728503, 23409858990647, 23409892282935, 23409892545079]

private def localRows179 : List LiftReceipt := [liftRows91[18]'(by decide), liftRows92[18]'(by decide), liftRows92[2]'(by decide), liftRows93[2]'(by decide), liftRows91[26]'(by decide), liftRows92[26]'(by decide), liftRows92[10]'(by decide), liftRows93[10]'(by decide), liftRows91[22]'(by decide), liftRows92[22]'(by decide), liftRows92[6]'(by decide), liftRows93[6]'(by decide), liftRows91[30]'(by decide), liftRows92[30]'(by decide), liftRows92[14]'(by decide), liftRows93[14]'(by decide), liftRows91[20]'(by decide), liftRows92[20]'(by decide), liftRows92[4]'(by decide), liftRows93[4]'(by decide), liftRows91[28]'(by decide), liftRows92[28]'(by decide), liftRows92[12]'(by decide), liftRows93[12]'(by decide), liftRows91[24]'(by decide), liftRows92[24]'(by decide), liftRows92[8]'(by decide), liftRows93[8]'(by decide), liftRows92[0]'(by decide), liftRows93[0]'(by decide), liftRows92[16]'(by decide), liftRows93[16]'(by decide), liftRows91[19]'(by decide), liftRows92[19]'(by decide), liftRows92[3]'(by decide), liftRows93[3]'(by decide), liftRows91[27]'(by decide), liftRows92[27]'(by decide), liftRows92[11]'(by decide), liftRows93[11]'(by decide), liftRows91[23]'(by decide), liftRows92[23]'(by decide), liftRows92[7]'(by decide), liftRows93[7]'(by decide), liftRows91[31]'(by decide), liftRows92[31]'(by decide), liftRows92[15]'(by decide), liftRows93[15]'(by decide), liftRows91[21]'(by decide), liftRows92[21]'(by decide), liftRows92[5]'(by decide), liftRows93[5]'(by decide), liftRows91[29]'(by decide), liftRows92[29]'(by decide), liftRows92[13]'(by decide), liftRows93[13]'(by decide), liftRows91[25]'(by decide), liftRows92[25]'(by decide), liftRows92[9]'(by decide), liftRows93[9]'(by decide), liftRows92[1]'(by decide), liftRows93[1]'(by decide), liftRows92[17]'(by decide), liftRows93[17]'(by decide)]

private theorem alignedRows179 :
    localRows179.map (fun row => row.record.core) = localKeys179 := by rfl

private def localPlan179 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[34]'(by decide), batch0[61]'(by decide), batch1[0]'(by decide), batch1[31]'(by decide), batch1[33]'(by decide), batch3[28]'(by decide),
  batch9[32]'(by decide), batch17[56]'(by decide), batch18[40]'(by decide), batch19[18]'(by decide), batch21[45]'(by decide), batch27[34]'(by decide),
  batch27[63]'(by decide), batch28[5]'(by decide), batch33[52]'(by decide), batch33[57]'(by decide), batch35[5]'(by decide), batch38[61]'(by decide),
  batch42[55]'(by decide), batch46[22]'(by decide), batch58[49]'(by decide), batch63[39]'(by decide)
]
  ears := #[]
  accepted := localKeys179.contains
  exactCore := true

private def localIndex179 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17918743036439, 3, [0, 3, 7, 9], 21⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨26699799478807, 3, [0, 4, 8], 17⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17901559501367, 2, [0, 3, 4, 5, 9], 26⟩,
  ⟨17901630276151, 3, [0, 6, 8, 9], 30⟩, ⟨17905854202423, 3, [0, 5, 7, 9], 39⟩, ⟨17905887498775, 2, [0, 3, 6, 7, 9], 21⟩, ⟨17908001427991, 3, [0, 7, 9], 23⟩, ⟨17918739108375, 3, [0, 4, 7, 9], 31⟩, ⟨18451314790967, 3, [1, 4, 9], 21⟩,
  ⟨18451315053079, 2, [0, 1, 4, 5, 6], 18⟩, ⟨18451318981175, 2, [0, 2, 6, 8, 9], 18⟩, ⟨20100582494743, 2, [0, 1, 4, 8, 9], 16⟩, ⟨20100586422839, 3, [6, 8, 9], 20⟩, ⟨20102729716247, 3, [0, 4, 6], 24⟩, ⟨26697651999287, 3, [0, 8, 9], 24⟩,
  ⟨17901563179575, 3, [0, 4, 8, 9], 34⟩, ⟨17901579948599, 3, [0, 6, 8, 9], 30⟩, ⟨17905858134583, 3, [0, 3, 8, 9], 39⟩, ⟨17920886329911, 3, [0, 1, 7, 9], 27⟩
]

private theorem localIndexSound179 : checkSeedIndex localPlan179 localIndex179 = true :=
  index_of_summary_map localPlan179 (by decide +kernel)

private def localTags179 : Array Nat :=
  #[
  3831295851486814617343983044943342565509482891107762189, 4118643150061573680066710419985136285336753790035558441, 3927078284404074089276327643344231495345029376029818927, 4501768496800599021514314302083147365418961548983599146,
  3735507572652208844906760310141006156577038945808486404, 4022860808019847149035749323080289979493162963673088040, 3831295851488197546042082693232218735271964404668629035, 4118643150061573679999210560824183267911440305821974569,
  2969248200949283951411008801502709280181126737156112431, 4501768587586934745304097508495421944673082229387231264, 393378457470966894666806230775642716307629202585921982481, 392702051038421301708248815282453002341877204146668572673,
  392516422883180060534424503809153164822795673519878901775, 4124572462336645334590571144063351256448820128910413832, 393761584188511810225978998635085004413610257193299410991, 4501768587297025057723199407655457607128653530075893771,
  393570020874786858417423043226915260648883747216478375940, 3160818821779622307883271846162133201347946899869011970, 393665803217207692172331601945888110089634068513084080162, 3262540888138717645516602931755518930409548291817209897,
  3933026686631341518007475166579485281253286089165635623, 3070987714518003757578431610685626928404424941583925290, 393947203665374836065382605321074165090192822251674533921, 393282670653590708642075916671802524755857281511722651662,
  393665784217686406870526165438824332018783916533681160226, 392995326278132114660031025871062600355291397156529373225, 4501768496800599000376152045404177440928872420400041984, 4501768587586934745304097508495497024068191338216755217,
  392702051038419920842372696095328944553712240796854259729, 392702051038421301708248815282453002343022824743743979563, 4118643150060188369397556847851211905023237121802768398, 4124592923359567967231426000571412522281651563647795247,
  4501768496800599000376152045404252428090841574239436847, 4501768587297025057723199407655532686520103463941771268, 1399942951448186530598470773694802351230980
]

private theorem localCoverage179 :
    indexedCliqueCoverage localPlan179 localIndex179 17901563171383 34976323891767 localTags179 = true := by decide +kernel

theorem localCovered179 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901563171383 x) (upper : packedSubset x 34976323891767)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan179 localIndex179 localIndexSound179
    localCoverage179 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows179 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8

namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys180 : List Nat := [17901563171343]

private def localRows180 : List LiftReceipt := [liftRows93[18]'(by decide)]

private theorem alignedRows180 :
    localRows180.map (fun row => row.record.core) = localKeys180 := by rfl

private def localPlan180 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[52]'(by decide), batch0[55]'(by decide), batch0[60]'(by decide), batch1[11]'(by decide), batch1[20]'(by decide), batch1[23]'(by decide),
  batch4[19]'(by decide), batch4[20]'(by decide), batch4[38]'(by decide), batch5[21]'(by decide), batch5[35]'(by decide), batch7[41]'(by decide),
  batch8[40]'(by decide), batch9[38]'(by decide), batch16[22]'(by decide), batch30[57]'(by decide), batch39[18]'(by decide)
]
  ears := #[]
  accepted := localKeys180.contains
  exactCore := true

private def localIndex180 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17905858134543, 3, [3, 8, 9], 24⟩, ⟨17910153101839, 3, [2, 6, 9], 20⟩, ⟨17918743036431, 3, [8, 9], 22⟩, ⟨18451318981135, 3, [1, 4, 8], 24⟩, ⟨20100586422799, 3, [6, 8, 9], 21⟩, ⟨22299609678351, 3, [2, 3, 8], 24⟩,
  ⟨17901563171359, 2, [1, 4, 6, 8, 9], 30⟩, ⟨17901563171375, 2, [1, 4, 6, 8, 9], 29⟩, ⟨17901563179535, 2, [0, 1, 3, 4, 8], 28⟩, ⟨17901563433487, 2, [1, 4, 6, 8], 27⟩, ⟨17901563695631, 2, [1, 6, 8, 9], 26⟩, ⟨17901579948559, 3, [1, 6, 8], 25⟩,
  ⟨17901596725775, 3, [6, 8, 9], 32⟩, ⟨17901630280207, 3, [4, 6, 8, 9], 24⟩, ⟨17903710654991, 3, [4, 6, 9], 32⟩, ⟨19001074799119, 2, [0, 1, 3, 6, 8], 17⟩, ⟨26697656193551, 3, [4, 6, 8], 19⟩
]

private theorem localIndexSound180 : checkSeedIndex localPlan180 localIndex180 = true :=
  index_of_summary_map localPlan180 (by decide +kernel)

private def localTags180 : Array Nat :=
  #[
  3256601254607680139049144342970379946981235082668605444, 392516411191166961908251052018668188419498466702216658983, 5995171217685453490165716444793061038137545221738497
]

private theorem localCoverage180 :
    indexedCliqueCoverage localPlan180 localIndex180 17901563171343 34976323891775 localTags180 = true := by decide +kernel

theorem localCovered180 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901563171343 x) (upper : packedSubset x 34976323891775)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan180 localIndex180 localIndexSound180
    localCoverage180 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows180 kept (equal rfl ▸ correct) noClique

private def localKeys181 : List Nat := [17901563171607, 17901596726039, 17901630280471]

private def localRows181 : List LiftReceipt := [liftRows93[19]'(by decide), liftRows93[21]'(by decide), liftRows93[20]'(by decide)]

private theorem alignedRows181 :
    localRows181.map (fun row => row.record.core) = localKeys181 := by rfl

private def localPlan181 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[61]'(by decide), batch1[0]'(by decide), batch1[24]'(by decide), batch3[28]'(by decide), batch4[24]'(by decide), batch4[34]'(by decide),
  batch5[36]'(by decide), batch9[32]'(by decide), batch10[2]'(by decide), batch15[20]'(by decide), batch16[18]'(by decide), batch17[43]'(by decide),
  batch20[6]'(by decide), batch20[36]'(by decide), batch27[34]'(by decide), batch27[36]'(by decide), batch28[7]'(by decide), batch31[31]'(by decide),
  batch33[57]'(by decide), batch33[59]'(by decide), batch34[24]'(by decide), batch34[28]'(by decide), batch36[61]'(by decide), batch38[62]'(by decide),
  batch39[35]'(by decide), batch42[51]'(by decide), batch43[30]'(by decide), batch46[21]'(by decide), batch46[23]'(by decide), batch60[12]'(by decide),
  batch60[34]'(by decide), batch75[33]'(by decide), batch75[37]'(by decide), batch75[48]'(by decide), batch86[22]'(by decide)
]
  ears := #[]
  accepted := localKeys181.contains
  exactCore := true

private def localIndex181 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17918743036439, 3, [0, 3, 7, 9], 21⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨22299672592919, 2, [0, 2, 6, 7, 8], 14⟩, ⟨17901559501367, 2, [0, 3, 4, 5, 9], 26⟩, ⟨17901563171599, 3, [6, 8, 9], 32⟩, ⟨17901563175703, 2, [0, 3, 4, 8, 9], 28⟩,
  ⟨17901563695639, 3, [0, 3, 5, 9], 31⟩, ⟨17901630276151, 3, [0, 6, 8, 9], 30⟩, ⟨17901659640343, 3, [0, 6, 8, 9], 30⟩, ⟨17903706456887, 3, [0, 3, 4, 9], 29⟩, ⟨17903710651159, 3, [0, 6, 7, 9], 33⟩, ⟨17905853944599, 3, [0, 3, 7, 9], 29⟩,
  ⟨17910153102103, 3, [0, 3, 6, 9], 20⟩, ⟨17910216016663, 3, [0, 6, 9], 24⟩, ⟨18451314790967, 3, [1, 4, 9], 21⟩, ⟨18451314791191, 3, [0, 4, 6], 19⟩, ⟨18451318981399, 3, [0, 8, 9], 28⟩, ⟨19001137713687, 3, [0, 6, 8], 24⟩,
  ⟨20100586422839, 3, [6, 8, 9], 20⟩, ⟨20100586423063, 3, [0, 3, 8], 17⟩, ⟨20100615782935, 3, [0, 2, 8, 9], 18⟩, ⟨20100649337623, 3, [0, 6, 8], 24⟩, ⟨22299609678615, 3, [0, 3, 9], 23⟩, ⟨26697651999511, 3, [0, 6, 8], 15⟩,
  ⟨26697685553687, 3, [6, 8, 9], 16⟩, ⟨17901563171639, 3, [0, 3, 8, 9], 17⟩, ⟨17901563433751, 3, [0, 5, 8, 9], 32⟩, ⟨17901579944759, 3, [6, 8, 9], 28⟩, ⟨17901579948823, 3, [0, 6, 8, 9], 39⟩, ⟨17910153102135, 3, [0, 3, 8, 9], 28⟩,
  ⟨17910182466327, 3, [0, 3, 6, 9], 22⟩, ⟨19001074795319, 3, [0, 3, 8, 9], 19⟩, ⟨19001074799383, 3, [0, 3, 8, 9], 19⟩, ⟨19001104155447, 3, [0, 3, 5, 8], 27⟩, ⟨26697723302423, 3, [0, 6, 8], 24⟩
]

private theorem localIndexSound181 : checkSeedIndex localPlan181 localIndex181 = true :=
  index_of_summary_map localPlan181 (by decide +kernel)

private def localTags181 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 395389863714472812472824435969454391017693572284540911649, 3735507572652208823696228356079697645710090421441400847, 393569997491029653674616037229599414814159386181500469288,
  4118643150060188369397556847851211903877053527530016779, 395006723752470716613711678445800299351866642446469824559, 3160818821779622307883271846162057882137283585008865286, 393186889682621096002702867377818784316731055981575208994,
  394432062679542230821028508392708787350075964713900576775, 392803787719349373564082816518924501088073422643270848530, 4100
]

private theorem localCoverage181 :
    indexedCliqueCoverage localPlan181 localIndex181 17901563171591 34976323892031 localTags181 = true := by decide +kernel

theorem localCovered181 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901563171591 x) (upper : packedSubset x 34976323892031)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan181 localIndex181 localIndexSound181
    localCoverage181 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows181 kept (equal rfl ▸ correct) noClique

private def localKeys182 : List Nat := [17901563171479, 17901563171735]

private def localRows182 : List LiftReceipt := [liftRows93[22]'(by decide), liftRows93[23]'(by decide)]

private theorem alignedRows182 :
    localRows182.map (fun row => row.record.core) = localKeys182 := by rfl

private def localPlan182 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[61]'(by decide), batch1[50]'(by decide), batch2[60]'(by decide), batch3[2]'(by decide), batch3[30]'(by decide), batch4[23]'(by decide),
  batch6[50]'(by decide), batch6[57]'(by decide), batch8[3]'(by decide), batch10[2]'(by decide), batch15[22]'(by decide), batch15[32]'(by decide),
  batch17[42]'(by decide), batch27[30]'(by decide), batch27[35]'(by decide), batch36[61]'(by decide), batch38[56]'(by decide), batch42[50]'(by decide),
  batch42[56]'(by decide), batch47[0]'(by decide), batch47[41]'(by decide), batch47[54]'(by decide), batch60[13]'(by decide), batch60[14]'(by decide),
  batch75[36]'(by decide), batch78[45]'(by decide), batch81[33]'(by decide), batch85[37]'(by decide)
]
  ears := #[]
  accepted := localKeys182.contains
  exactCore := true

private def localIndex182 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17918743036439, 3, [0, 3, 7, 9], 21⟩, ⟨17901558981527, 2, [0, 3, 4, 5, 6], 28⟩, ⟨17901559235479, 3, [0, 3, 5, 9], 35⟩, ⟨17901559239319, 2, [0, 3, 4, 5, 9], 27⟩, ⟨17901559501463, 3, [0, 3, 5, 9], 33⟩, ⟨17901563171471, 3, [6, 8, 9], 37⟩,
  ⟨17901575750551, 3, [0, 3, 8, 9], 35⟩, ⟨17901575754391, 3, [0, 8, 9], 28⟩, ⟨17901592531607, 3, [0, 3, 6, 9], 24⟩, ⟨17901659640343, 3, [0, 6, 8, 9], 30⟩, ⟨17903706456983, 3, [0, 3, 7, 9], 35⟩, ⟨17903706460823, 3, [0, 7, 9], 23⟩,
  ⟨17905853944471, 3, [0, 3, 7, 9], 31⟩, ⟨18451314787223, 3, [1, 3, 8], 21⟩, ⟨18451314791063, 3, [0, 4, 9], 19⟩, ⟨22299609678615, 3, [0, 3, 9], 23⟩, ⟨26697651995543, 3, [0, 3, 8, 9], 17⟩, ⟨17901563171511, 3, [0, 3, 8, 9], 39⟩,
  ⟨17901563179671, 3, [0, 3, 4], 33⟩, ⟨17901592531863, 3, [0, 3, 6, 9], 29⟩, ⟨17901626086295, 3, [0, 3, 5, 6], 26⟩, ⟨17901630280343, 3, [0, 3, 6], 24⟩, ⟨17910153102231, 3, [0, 3, 9], 23⟩, ⟨17910153106071, 3, [0, 3, 6, 9], 29⟩,
  ⟨19001074799255, 3, [0, 3, 8, 9], 25⟩, ⟨20100586427031, 3, [0, 3, 6], 24⟩, ⟨22299609682583, 3, [0, 3, 8], 19⟩, ⟨26697656193687, 3, [0, 6, 8], 15⟩
]

private theorem localIndexSound182 : checkSeedIndex localPlan182 localIndex182 = true :=
  index_of_summary_map localPlan182 (by decide +kernel)

private def localTags182 : Array Nat :=
  #[
  2969248110027757063383897408405693854028420031537414152, 394719407145965565509786868358490904724758191379289538592, 392707978979647944207937192859225651276302987675447463960, 2298771080231360411963252728277938891658268333543919619,
  4501768496800599000376152045404177440928872420400037913, 392899558460521137185010531234025283075757001121572261904, 75651255170458831687684
]

private theorem localCoverage182 :
    indexedCliqueCoverage localPlan182 localIndex182 17901563171463 34976323892159 localTags182 = true := by decide +kernel

theorem localCovered182 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901563171463 x) (upper : packedSubset x 34976323892159)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan182 localIndex182 localIndexSound182
    localCoverage182 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows182 kept (equal rfl ▸ correct) noClique

private def localKeys183 : List Nat := []

private def localRows183 : List LiftReceipt := []

private theorem alignedRows183 :
    localRows183.map (fun row => row.record.core) = localKeys183 := by rfl

private def localPlan183 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch3[56]'(by decide), batch4[21]'(by decide), batch4[22]'(by decide), batch4[23]'(by decide), batch4[24]'(by decide)
]
  ears := #[]
  accepted := localKeys183.contains
  exactCore := true

private def localIndex183 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901563167327, 3, [1, 8, 9], 33⟩, ⟨17901563171407, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17901563171415, 3, [0, 3, 8, 9], 36⟩, ⟨17901563171471, 3, [6, 8, 9], 37⟩, ⟨17901563171599, 3, [6, 8, 9], 32⟩
]

private theorem localIndexSound183 : checkSeedIndex localPlan183 localIndex183 = true :=
  index_of_summary_map localPlan183 (by decide +kernel)

private def localTags183 : Array Nat :=
  #[
  4405930526064275844835261102451440613724836703488180231, 24181331600886830758465689184148557926402
]

private theorem localCoverage183 :
    indexedCliqueCoverage localPlan183 localIndex183 17901563171399 34976323892223 localTags183 = true := by decide +kernel

theorem localCovered183 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901563171399 x) (upper : packedSubset x 34976323892223)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan183 localIndex183 localIndexSound183
    localCoverage183 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows183 kept (equal rfl ▸ correct) noClique

private def localKeys184 : List Nat := []

private def localRows184 : List LiftReceipt := []

private theorem alignedRows184 :
    localRows184.map (fun row => row.record.core) = localKeys184 := by rfl

private def localPlan184 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  
]
  ears := #[]
  accepted := localKeys184.contains
  exactCore := true

private def localIndex184 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound184 : checkSeedIndex localPlan184 localIndex184 = true :=
  index_of_summary_map localPlan184 (by decide +kernel)

private def localTags184 : Array Nat :=
  #[
  46
]

private theorem localCoverage184 :
    indexedCliqueCoverage localPlan184 localIndex184 17901563169287 34976323889703 localTags184 = true := by decide +kernel

theorem localCovered184 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901563169287 x) (upper : packedSubset x 34976323889703)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan184 localIndex184 localIndexSound184
    localCoverage184 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows184 kept (equal rfl ▸ correct) noClique

private def localKeys185 : List Nat := [17901563169303, 17901563177495, 17901563431447, 17901563439639, 17901596723735, 17901596985879, 17901630278167, 17903710652951, 17903710915095, 17903744207383, 17903744469527, 17910153103895, 17910153366039, 17910186658327, 17910186920471, 17912300587543, 17912300849687, 17912334141975, 17912334404119, 19001074797079, 19001075059223, 19001108351511, 19001108613655, 19003222280727, 19003222542871, 19003255835159, 19003256097303, 19009664731671, 19009664993815, 19009698286103, 19009698548247, 19011812215319, 19011812477463, 19011845769751, 19011846031895, 20100586424855, 22299609680407, 22299609942551, 22299643234839, 22299643496983, 22301757164055, 22301757426199, 22301790718487, 22301790980631, 22308199614999, 22308199877143, 22308233169431, 22308233431575, 22310347098647, 22310347360791, 22310380653079, 22310380915223, 23399121308183, 23399121570327, 23399154862615, 23399155124759, 23401268791831, 23401269053975, 23401302346263, 23401302608407, 23407711242775, 23407711504919, 23407744797207, 23407745059351, 23409858726423, 23409858988567, 23409892280855, 23409892542999, 26697656191511]

private def localRows185 : List LiftReceipt := [liftRows93[24]'(by decide), liftRows95[27]'(by decide), liftRows94[27]'(by decide), liftRows95[28]'(by decide), liftRows94[11]'(by decide), liftRows95[11]'(by decide), liftRows94[10]'(by decide), liftRows94[2]'(by decide), liftRows95[3]'(by decide), liftRows94[19]'(by decide), liftRows95[19]'(by decide), liftRows93[30]'(by decide), liftRows94[31]'(by decide), liftRows94[15]'(by decide), liftRows95[15]'(by decide), liftRows94[6]'(by decide), liftRows95[7]'(by decide), liftRows94[23]'(by decide), liftRows95[23]'(by decide), liftRows93[28]'(by decide), liftRows94[29]'(by decide), liftRows94[13]'(by decide), liftRows95[13]'(by decide), liftRows94[4]'(by decide), liftRows95[5]'(by decide), liftRows94[21]'(by decide), liftRows95[21]'(by decide), liftRows94[0]'(by decide), liftRows95[1]'(by decide), liftRows94[17]'(by decide), liftRows95[17]'(by decide), liftRows94[8]'(by decide), liftRows95[9]'(by decide), liftRows94[25]'(by decide), liftRows95[25]'(by decide), liftRows93[27]'(by decide), liftRows93[26]'(by decide), liftRows94[28]'(by decide), liftRows94[12]'(by decide), liftRows95[12]'(by decide), liftRows94[3]'(by decide), liftRows95[4]'(by decide), liftRows94[20]'(by decide), liftRows95[20]'(by decide), liftRows93[31]'(by decide), liftRows95[0]'(by decide), liftRows94[16]'(by decide), liftRows95[16]'(by decide), liftRows94[7]'(by decide), liftRows95[8]'(by decide), liftRows94[24]'(by decide), liftRows95[24]'(by decide), liftRows93[29]'(by decide), liftRows94[30]'(by decide), liftRows94[14]'(by decide), liftRows95[14]'(by decide), liftRows94[5]'(by decide), liftRows95[6]'(by decide), liftRows94[22]'(by decide), liftRows95[22]'(by decide), liftRows94[1]'(by decide), liftRows95[2]'(by decide), liftRows94[18]'(by decide), liftRows95[18]'(by decide), liftRows94[9]'(by decide), liftRows95[10]'(by decide), liftRows94[26]'(by decide), liftRows95[26]'(by decide), liftRows93[25]'(by decide)]

private theorem alignedRows185 :
    localRows185.map (fun row => row.record.core) = localKeys185 := by rfl

private def localPlan185 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[30]'(by decide), batch0[34]'(by decide), batch0[51]'(by decide), batch0[61]'(by decide), batch1[0]'(by decide), batch1[24]'(by decide),
  batch1[31]'(by decide), batch1[33]'(by decide), batch3[35]'(by decide), batch5[34]'(by decide), batch6[63]'(by decide), batch7[22]'(by decide),
  batch7[40]'(by decide), batch10[1]'(by decide), batch15[61]'(by decide), batch16[23]'(by decide), batch17[1]'(by decide), batch17[59]'(by decide),
  batch18[8]'(by decide), batch20[0]'(by decide), batch20[8]'(by decide), batch20[40]'(by decide), batch22[17]'(by decide), batch27[40]'(by decide),
  batch28[8]'(by decide), batch29[23]'(by decide), batch29[47]'(by decide), batch33[53]'(by decide), batch33[61]'(by decide), batch34[24]'(by decide),
  batch34[30]'(by decide), batch35[4]'(by decide), batch35[39]'(by decide), batch35[40]'(by decide), batch36[26]'(by decide), batch36[63]'(by decide),
  batch39[22]'(by decide), batch39[34]'(by decide), batch40[51]'(by decide), batch40[61]'(by decide), batch47[56]'(by decide), batch75[26]'(by decide),
  batch75[40]'(by decide), batch75[57]'(by decide), batch78[51]'(by decide), batch80[38]'(by decide), batch84[56]'(by decide), batch85[40]'(by decide),
  batch86[21]'(by decide), batch87[54]'(by decide), batch97[25]'(by decide)
]
  ears := #[]
  accepted := localKeys185.contains
  exactCore := true

private def localIndex185 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901592535575, 2, [0, 1, 3, 4, 6], 23⟩, ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17905853948439, 3, [0, 1, 4, 7], 22⟩, ⟨17918743036439, 3, [0, 3, 7, 9], 21⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨22299672592919, 2, [0, 2, 6, 7, 8], 14⟩,
  ⟨26699799478807, 3, [0, 4, 8], 17⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17901559507479, 2, [3, 4, 5, 6, 7], 26⟩, ⟨17901563693591, 3, [0, 3, 4, 5], 31⟩, ⟨17901575760407, 2, [0, 1, 3, 4, 6], 25⟩, ⟨17901576014343, 2, [0, 1, 3, 4, 6], 25⟩,
  ⟨17901579946519, 3, [3, 4, 6, 8], 31⟩, ⟨17901659638295, 3, [0, 3, 4, 6], 25⟩, ⟨17903706726935, 3, [0, 1, 4], 24⟩, ⟨17903710659095, 3, [0, 4, 9], 24⟩, ⟨17903773567511, 3, [0, 4, 6, 9], 33⟩, ⟨17905854204439, 3, [0, 4, 5, 7], 35⟩,
  ⟨17905858136599, 3, [0, 3, 9], 23⟩, ⟨17910149177879, 3, [0, 4, 9], 24⟩, ⟨17910153110039, 3, [0, 4, 6], 26⟩, ⟨17910220210711, 3, [0, 3, 4, 6], 30⟩, ⟨17920886327831, 3, [0, 4, 7, 9], 31⟩, ⟨18451314797079, 3, [0, 2, 4], 19⟩,
  ⟨18451318983191, 3, [3, 4, 8], 20⟩, ⟨18453462272535, 2, [0, 2, 4, 6, 9], 18⟩, ⟨18459904723479, 3, [4, 6, 7], 21⟩, ⟨20100582498839, 3, [0, 4, 8], 21⟩, ⟨20100586430999, 3, [0, 4, 6], 15⟩, ⟨20100615782935, 3, [0, 2, 8, 9], 18⟩,
  ⟨20100649339415, 3, [0, 3, 4, 6], 22⟩, ⟨20102729714199, 2, [0, 1, 4, 6, 7], 16⟩, ⟨20109172425239, 2, [0, 1, 4, 8], 16⟩, ⟨20109176357399, 3, [0, 3, 4, 6], 26⟩, ⟨21200094118423, 3, [4, 7, 8], 20⟩, ⟨22299609686551, 3, [0, 7, 8], 16⟩,
  ⟨26697656451607, 3, [0, 4, 5, 8], 20⟩, ⟨26697685551639, 3, [0, 3, 6, 8], 20⟩, ⟨28896679445015, 3, [0, 3, 8], 15⟩, ⟨31095702700567, 3, [0, 3, 8], 17⟩, ⟨17901630286359, 3, [0, 3, 4, 6], 30⟩, ⟨19001070871063, 2, [0, 1, 4, 8], 18⟩,
  ⟨19001074803223, 2, [0, 2, 4, 6, 8], 18⟩, ⟨19001137711639, 3, [0, 3, 6, 8], 33⟩, ⟨20100586686983, 3, [0, 6, 8], 19⟩, ⟨21200098052631, 3, [0, 3, 4, 8], 28⟩, ⟨24498632935959, 3, [0, 3, 4, 8], 25⟩, ⟨26697656199703, 2, [0, 3, 4, 6, 8], 15⟩,
  ⟨26697723300375, 3, [0, 3, 6, 8], 21⟩, ⟨27797163624983, 3, [0, 3, 8], 26⟩, ⟨22299609950727, 3, [4, 7, 8], 17⟩
]

private theorem localIndexSound185 : checkSeedIndex localPlan185 localIndex185 = true :=
  index_of_summary_map localPlan185 (by decide +kernel)

private def localTags185 : Array Nat :=
  #[
  3831295851486814617343983044943342565509482891107762189, 395958604062759934687641447421466909421902135447383572521, 392612222854674498155648598073399578886624469512067026990, 395485627056969561882551034035195426806065819698059477026,
  394048906732233567341594877892539447866663287963286896681, 4501768587341626548120260653938529043673950252821446688, 394623633481701318461485241268092985421940897112068657158, 392893612981029538496108342502723717916578761400477945859,
  392612222854362276833833427879335264192576525579888168991, 396916413775801115202858150419992294807519560100271296530, 3160818821779622329104513155132835032181512736474009605, 395102547016802209595204762294708875827507639485366468642,
  3262543811431907099242687191212797572644619180558647337, 3933048609222803717146840328961070723109538793303572519, 3071003790879913604890241339424711071214935875103948842, 392893612981029538496108342502723717916578761400477941793,
  392612222854362287042304435507489168093814748532934512669, 395294065114361325775251048359943103330484946811457306658, 394048908193757504737131592877488889374469741117188997161, 3735507572652208823695905100241729135252990630722015245,
  4022860808666579989111245785194014652809293458462801960, 3831295851488198226674317899628155782787168093873307691, 4118643150061579464815025107353666701952334429707436073, 3256601254609069192819465162877593185805326738142986287,
  3933051532203777633754146033961037923138592150118727719, 3735507663328429896505364833585132162736385781423341610, 4022860808376660433341706977102342102812810362365739048, 2496293117839580409829410155216786997931436267789025323,
  4124620691890677254386871865662830893788468774684327967, 395581450411821162532533635240149979903476962853996724271, 4501768587363927293318791277080064761946598614593900568, 394815196885833492644881483552541305018713245113324146695,
  392893612981028156949667489473722733200520369904806858756, 395767042120153090314001250806784451538252526016736985131, 4124578308343194658202243958802682121580916220540555295, 395294065114361325775256240656801638158113494861584203823,
  2969248110027757063383897413352693977575945749959807001, 4028838350428775564152649420353166037956030551119953952, 392324903324119306363877381762571014554302022309532925995, 3831295851486814617343983044943342565509482891375546378,
  393953149144487327870860588120022271202762818587263107113, 75706593432350828335118
]

private theorem localCoverage185 :
    indexedCliqueCoverage localPlan185 localIndex185 17901563169303 34976323889687 localTags185 = true := by decide +kernel

theorem localCovered185 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901563169303 x) (upper : packedSubset x 34976323889687)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan185 localIndex185 localIndexSound185
    localCoverage185 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows185 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8

namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys186 : List Nat := [17901563169335, 17901563431479, 17901596723767, 17901596985911, 17903710652983, 17903710915127, 17903744207415, 17903744469559, 17910153103927, 17910153366071, 17910186658359, 17910186920503, 17912300587575, 17912300849719, 17912334142007, 17912334404151, 19001074797111, 19001075059255, 19001108351543, 19001108613687, 19003222280759, 19003222542903, 19003255835191, 19003256097335, 19009664731703, 19009664993847, 19009698286135, 19009698548279, 19011812215351, 19011812477495, 19011845769783, 19011846031927, 22299609680439, 22299609942583, 22299643234871, 22299643497015, 22301757164087, 22301757426231, 22301790718519, 22301790980663, 22308199615031, 22308199877175, 22308233169463, 22308233431607, 22310347098679, 22310347360823, 22310380653111, 22310380915255, 23399121308215, 23399121570359, 23399154862647, 23399155124791, 23401268791863, 23401269054007, 23401302346295, 23401302608439, 23407711242807, 23407711504951, 23407744797239, 23407745059383, 23409858726455, 23409858988599, 23409892280887, 23409892543031]

private def localRows186 : List LiftReceipt := [liftRows95[29]'(by decide), liftRows96[29]'(by decide), liftRows96[13]'(by decide), liftRows97[13]'(by decide), liftRows96[5]'(by decide), liftRows97[5]'(by decide), liftRows96[21]'(by decide), liftRows97[21]'(by decide), liftRows96[1]'(by decide), liftRows97[1]'(by decide), liftRows96[17]'(by decide), liftRows97[17]'(by decide), liftRows96[9]'(by decide), liftRows97[9]'(by decide), liftRows96[25]'(by decide), liftRows97[25]'(by decide), liftRows95[31]'(by decide), liftRows96[31]'(by decide), liftRows96[15]'(by decide), liftRows97[15]'(by decide), liftRows96[7]'(by decide), liftRows97[7]'(by decide), liftRows96[23]'(by decide), liftRows97[23]'(by decide), liftRows96[3]'(by decide), liftRows97[3]'(by decide), liftRows96[19]'(by decide), liftRows97[19]'(by decide), liftRows96[11]'(by decide), liftRows97[11]'(by decide), liftRows96[27]'(by decide), liftRows97[27]'(by decide), liftRows95[30]'(by decide), liftRows96[30]'(by decide), liftRows96[14]'(by decide), liftRows97[14]'(by decide), liftRows96[6]'(by decide), liftRows97[6]'(by decide), liftRows96[22]'(by decide), liftRows97[22]'(by decide), liftRows96[2]'(by decide), liftRows97[2]'(by decide), liftRows96[18]'(by decide), liftRows97[18]'(by decide), liftRows96[10]'(by decide), liftRows97[10]'(by decide), liftRows96[26]'(by decide), liftRows97[26]'(by decide), liftRows96[0]'(by decide), liftRows97[0]'(by decide), liftRows96[16]'(by decide), liftRows97[16]'(by decide), liftRows96[8]'(by decide), liftRows97[8]'(by decide), liftRows96[24]'(by decide), liftRows97[24]'(by decide), liftRows96[4]'(by decide), liftRows97[4]'(by decide), liftRows96[20]'(by decide), liftRows97[20]'(by decide), liftRows96[12]'(by decide), liftRows97[12]'(by decide), liftRows96[28]'(by decide), liftRows97[28]'(by decide)]

private theorem alignedRows186 :
    localRows186.map (fun row => row.record.core) = localKeys186 := by rfl

private def localPlan186 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[34]'(by decide), batch0[61]'(by decide), batch1[0]'(by decide), batch1[31]'(by decide), batch1[33]'(by decide), batch1[52]'(by decide),
  batch3[22]'(by decide), batch7[22]'(by decide), batch7[40]'(by decide), batch8[63]'(by decide), batch17[56]'(by decide), batch18[8]'(by decide),
  batch19[17]'(by decide), batch21[25]'(by decide), batch27[31]'(by decide), batch33[57]'(by decide), batch35[4]'(by decide), batch35[39]'(by decide),
  batch39[14]'(by decide), batch39[22]'(by decide), batch39[34]'(by decide), batch40[59]'(by decide)
]
  ears := #[]
  accepted := localKeys186.contains
  exactCore := true

private def localIndex186 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17918743036439, 3, [0, 3, 7, 9], 21⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨26699799478807, 3, [0, 4, 8], 17⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17901558983223, 3, [0, 1, 4, 9], 35⟩,
  ⟨17901559499319, 2, [0, 3, 4, 5, 9], 26⟩, ⟨17901576014343, 2, [0, 1, 3, 4, 6], 25⟩, ⟨17901579946519, 3, [3, 4, 6, 8], 31⟩, ⟨17901626083895, 3, [0, 3, 4, 6], 25⟩, ⟨17905854202423, 3, [0, 5, 7, 9], 39⟩, ⟨17905858136599, 3, [0, 3, 9], 23⟩,
  ⟨17908001425943, 2, [0, 3, 4, 7, 9], 21⟩, ⟨17918738844215, 3, [0, 3, 6, 7], 25⟩, ⟨18451314788919, 2, [0, 1, 4, 8, 9], 18⟩, ⟨20100586422839, 3, [6, 8, 9], 20⟩, ⟨20102729714199, 2, [0, 1, 4, 6, 7], 16⟩, ⟨20109172425239, 2, [0, 1, 4, 8], 16⟩,
  ⟨26697656189495, 3, [6, 8, 9], 17⟩, ⟨26697656451607, 3, [0, 4, 5, 8], 20⟩, ⟨26697685551639, 3, [0, 3, 6, 8], 20⟩, ⟨31095698506295, 3, [0, 1, 7, 8], 22⟩
]

private theorem localIndexSound186 : checkSeedIndex localPlan186 localIndex186 = true :=
  index_of_summary_map localPlan186 (by decide +kernel)

private def localTags186 : Array Nat :=
  #[
  3831295851486814617343983044943342565509482891107762189, 4118643150061573680071902716843671131412028360074330153, 3927078284404074089276327881028719056584786230371287087, 4501768496800599021514314302083147365418961548983599146,
  3735507572652208844860029638417819485379108366369624068, 4022860808019847149035749323080289979493162963673088040, 3831295851488197546057659583812658921436014410355114027, 4118643150061573679999210560824183267911440305821974569,
  2969248201016186867529796375620452283513055495208566831, 4501768587609235490502628131636957662945730590893211680, 393665800384946151063344012791886168948639998849393299474, 392702051038421301708248815282453002341877204146668572673,
  392516427267684972527133258420207662971644732487676530703, 4124572462336645334590571144063351256448820128910413835, 393761588573016722218703330136715107045344907650084896815, 4501768587297025057723199407655457607128653530075893774,
  393665801846090976471070439916112154972859918411614851076, 3160818821779622307883271846162133219791594761719910402, 393761585650013447556887109135628371957521789860482318370, 3262540888205620221404946315835659222305905874471354409,
  3933028148132978848910393370264317997536305745098178599, 3070992099089819006735071150838657449823781785533349930, 394138765607983072172677398699467953738145164641947484193, 393570017952030276221490125815468586373295946548321521679,
  393761565188990524924173562128021226342760087728817635362, 393282673576593982984643765637867779839363481296284811305, 4501768496800599000376152045404177440928872420400041984, 4501768587631536235701158754778568479060795084891688978,
  392702051038419920842372696095328944553712240809739227155, 392702051038421301708248815282453002343023106218720690219, 4118643150060188369397556847851211905024081546733031441, 4124595846362842629037262407942286917560793652106821679,
  4501768496800599000376152045404252428091404532782923823, 4501768587297025057723199407655532723413591611360874500, 1395519285869560451158158700509792885018628
]

private theorem localCoverage186 :
    indexedCliqueCoverage localPlan186 localIndex186 17901563169335 34976323889719 localTags186 = true := by decide +kernel

theorem localCovered186 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901563169335 x) (upper : packedSubset x 34976323889719)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan186 localIndex186 localIndexSound186
    localCoverage186 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows186 kept (equal rfl ▸ correct) noClique

private def localKeys187 : List Nat := []

private def localRows187 : List LiftReceipt := []

private theorem alignedRows187 :
    localRows187.map (fun row => row.record.core) = localKeys187 := by rfl

private def localPlan187 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[1]'(by decide), batch0[20]'(by decide), batch0[50]'(by decide), batch0[55]'(by decide), batch0[60]'(by decide), batch1[8]'(by decide),
  batch1[14]'(by decide), batch1[20]'(by decide), batch1[23]'(by decide), batch1[28]'(by decide), batch3[23]'(by decide), batch4[12]'(by decide),
  batch4[37]'(by decide), batch5[20]'(by decide), batch7[39]'(by decide), batch8[39]'(by decide), batch9[37]'(by decide), batch16[21]'(by decide)
]
  ears := #[]
  accepted := localKeys187.contains
  exactCore := true

private def localIndex187 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901558975023, 3, [1, 3, 4, 6], 32⟩, ⟨17901563169295, 3, [6, 8, 9], 13⟩, ⟨17905853942287, 3, [3, 7, 9], 24⟩, ⟨17910153101839, 3, [2, 6, 9], 20⟩, ⟨17918743036431, 3, [8, 9], 22⟩, ⟨18451314788879, 3, [1, 4, 8], 24⟩,
  ⟨19001070602767, 3, [2, 3, 8], 21⟩, ⟨20100586422799, 3, [6, 8, 9], 21⟩, ⟨22299609678351, 3, [2, 3, 8], 24⟩, ⟨26697651997199, 3, [6, 7, 8], 15⟩, ⟨17901559499279, 3, [3, 5, 9], 33⟩, ⟨17901563169311, 3, [6, 8, 9], 30⟩,
  ⟨17901563177487, 2, [0, 3, 4, 6, 8], 28⟩, ⟨17901563431439, 2, [4, 6, 8, 9], 27⟩, ⟨17901579946511, 3, [6, 8, 9], 30⟩, ⟨17901596723727, 3, [6, 8, 9], 32⟩, ⟨17901630278159, 3, [1, 2, 4, 9], 35⟩, ⟨17903710652943, 2, [1, 2, 4, 6, 9], 22⟩
]

private theorem localIndexSound187 : checkSeedIndex localPlan187 localIndex187 = true :=
  index_of_summary_map localPlan187 (by decide +kernel)

private def localTags187 : Array Nat :=
  #[
  3256601254607680139049144342970379946981235082668605444, 392707976056577766991427583299847827878161311937845526567, 6002478569768252765279244069826611357169553200254979
]

private theorem localCoverage187 :
    indexedCliqueCoverage localPlan187 localIndex187 17901563169295 34976323889727 localTags187 = true := by decide +kernel

theorem localCovered187 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901563169295 x) (upper : packedSubset x 34976323889727)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan187 localIndex187 localIndexSound187
    localCoverage187 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows187 kept (equal rfl ▸ correct) noClique

private def localKeys188 : List Nat := [17901563169559, 17901563431703, 17901596723991, 17901596986135]

private def localRows188 : List LiftReceipt := [liftRows97[29]'(by decide), liftRows97[31]'(by decide), liftRows97[30]'(by decide), liftRows98[0]'(by decide)]

private theorem alignedRows188 :
    localRows188.map (fun row => row.record.core) = localKeys188 := by rfl

private def localPlan188 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[34]'(by decide), batch0[61]'(by decide), batch1[0]'(by decide), batch1[52]'(by decide), batch1[56]'(by decide), batch3[22]'(by decide),
  batch3[25]'(by decide), batch4[16]'(by decide), batch6[55]'(by decide), batch8[63]'(by decide), batch9[32]'(by decide), batch10[1]'(by decide),
  batch15[20]'(by decide), batch15[28]'(by decide), batch17[58]'(by decide), batch18[7]'(by decide), batch20[6]'(by decide), batch28[7]'(by decide),
  batch30[46]'(by decide), batch33[51]'(by decide), batch33[59]'(by decide), batch34[24]'(by decide), batch36[61]'(by decide), batch39[8]'(by decide),
  batch39[16]'(by decide), batch39[22]'(by decide), batch39[34]'(by decide), batch42[46]'(by decide), batch47[53]'(by decide), batch60[7]'(by decide),
  batch60[32]'(by decide), batch75[35]'(by decide), batch78[51]'(by decide), batch89[18]'(by decide)
]
  ears := #[]
  accepted := localKeys188.contains
  exactCore := true

private def localIndex188 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17918743036439, 3, [0, 3, 7, 9], 21⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨17901558983223, 3, [0, 1, 4, 9], 35⟩, ⟨17901558983447, 3, [0, 1, 4, 9], 38⟩, ⟨17901559499319, 2, [0, 3, 4, 5, 9], 26⟩,
  ⟨17901559499543, 3, [0, 3, 4, 5], 37⟩, ⟨17901563169551, 2, [1, 6, 8, 9], 31⟩, ⟨17901575752471, 3, [0, 6, 8, 9], 30⟩, ⟨17901626083895, 3, [0, 3, 4, 6], 25⟩, ⟨17901630276151, 3, [0, 6, 8, 9], 30⟩, ⟨17901659638295, 3, [0, 3, 4, 6], 25⟩,
  ⟨17903706456887, 3, [0, 3, 4, 9], 29⟩, ⟨17903706458903, 3, [0, 4, 7, 9], 32⟩, ⟨17905854202647, 3, [0, 5, 7, 9], 37⟩, ⟨17905858134807, 3, [0, 3, 5, 9], 41⟩, ⟨17910153102103, 3, [0, 3, 6, 9], 20⟩, ⟨18451318981399, 3, [0, 8, 9], 28⟩,
  ⟨19001070863127, 3, [0, 5, 7], 21⟩, ⟨20100582490903, 3, [4, 7, 8], 18⟩, ⟨20100586423063, 3, [0, 3, 8], 17⟩, ⟨20100615782935, 3, [0, 2, 8, 9], 18⟩, ⟨22299609678615, 3, [0, 3, 9], 23⟩, ⟨26697652257559, 3, [5, 8, 9], 16⟩,
  ⟨26697656189719, 3, [0, 6, 8], 15⟩, ⟨26697656451607, 3, [0, 4, 5, 8], 20⟩, ⟨26697685551639, 3, [0, 3, 6, 8], 20⟩, ⟨17901563169591, 3, [0, 3, 8, 9], 24⟩, ⟨17901630278423, 3, [0, 4, 5, 6], 29⟩, ⟨17910149171991, 3, [0, 4, 7, 9], 36⟩,
  ⟨17910182464279, 3, [0, 3, 6, 9], 22⟩, ⟨19001074797335, 3, [0, 3, 9], 23⟩, ⟨20100586686983, 3, [0, 6, 8], 19⟩, ⟨17901563431719, 3, [0, 3, 8, 9], 32⟩
]

private theorem localIndexSound188 : checkSeedIndex localPlan188 localIndex188 = true :=
  index_of_summary_map localPlan188 (by decide +kernel)

private def localTags188 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 395294084204670332090362324404880792873375028177105190945, 3160818821779622329166820321287186800588745371581222929, 393953166682908388574626216547082251159385747533314064418,
  2969248110027757063384220981167193307314440845410570241, 394144715472045104883496692916004065042678492138716594208, 3256601254607680139049466885758512957011379394807140370, 392516431652256796304482042285605985274831751838792417319,
  2394559359065967566777465234526214939724860775251972125, 392612236007297193798156117443056166403206289281787822106, 4103
]

private theorem localCoverage188 :
    indexedCliqueCoverage localPlan188 localIndex188 17901563169543 34976323889983 localTags188 = true := by decide +kernel

theorem localCovered188 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901563169543 x) (upper : packedSubset x 34976323889983)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan188 localIndex188 localIndexSound188
    localCoverage188 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows188 kept (equal rfl ▸ correct) noClique

private def localKeys189 : List Nat := [17901563169431, 17901596723863, 17910186658455]

private def localRows189 : List LiftReceipt := [liftRows98[1]'(by decide), liftRows98[2]'(by decide), liftRows98[3]'(by decide)]

private theorem alignedRows189 :
    localRows189.map (fun row => row.record.core) = localKeys189 := by rfl

private def localPlan189 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[61]'(by decide), batch1[0]'(by decide), batch1[33]'(by decide), batch1[50]'(by decide), batch2[60]'(by decide), batch3[25]'(by decide),
  batch4[15]'(by decide), batch5[16]'(by decide), batch5[34]'(by decide), batch6[53]'(by decide), batch10[1]'(by decide), batch15[26]'(by decide),
  batch18[8]'(by decide), batch20[5]'(by decide), batch27[32]'(by decide), batch34[24]'(by decide), batch35[33]'(by decide), batch36[60]'(by decide),
  batch38[41]'(by decide), batch39[34]'(by decide), batch40[61]'(by decide), batch42[44]'(by decide), batch42[48]'(by decide), batch47[52]'(by decide),
  batch75[34]'(by decide), batch78[44]'(by decide), batch82[46]'(by decide), batch85[36]'(by decide), batch88[15]'(by decide), batch97[29]'(by decide)
]
  ears := #[]
  accepted := localKeys189.contains
  exactCore := true

private def localIndex189 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17918743036439, 3, [0, 3, 7, 9], 21⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17901558981527, 2, [0, 3, 4, 5, 6], 28⟩, ⟨17901559235479, 3, [0, 3, 5, 9], 35⟩, ⟨17901559499543, 3, [0, 3, 4, 5], 37⟩,
  ⟨17901563169423, 3, [6, 8, 9], 43⟩, ⟨17901563429527, 3, [3, 5, 7, 8], 35⟩, ⟨17901563693591, 3, [0, 3, 4, 5], 31⟩, ⟨17901575752343, 3, [3, 6, 8], 26⟩, ⟨17901659638295, 3, [0, 3, 4, 6], 25⟩, ⟨17903706458775, 3, [0, 3, 4, 9], 27⟩,
  ⟨17905858136599, 3, [0, 3, 9], 23⟩, ⟨17910153101975, 3, [0, 3, 6], 15⟩, ⟨18451314789015, 2, [0, 2, 3, 5, 6], 18⟩, ⟨20100615782935, 3, [0, 2, 8, 9], 18⟩, ⟨20109172163223, 3, [3, 4, 6, 7], 21⟩, ⟨22299609678487, 3, [0, 3, 8], 15⟩,
  ⟨24498628739735, 3, [0, 2, 7, 8], 21⟩, ⟨26697685551639, 3, [0, 3, 6, 8], 20⟩, ⟨31095702700567, 3, [0, 3, 8], 17⟩, ⟨17901563169463, 3, [0, 3, 8, 9], 47⟩, ⟨17901563169687, 3, [0, 3, 5, 6], 27⟩, ⟨17901630278295, 3, [0, 3, 4, 6], 26⟩,
  ⟨19001074797207, 3, [0, 3, 5, 6], 23⟩, ⟨20100586424983, 3, [0, 3, 6], 15⟩, ⟨22308199613079, 3, [0, 3, 8], 19⟩, ⟨26697656191639, 3, [0, 3, 8], 15⟩, ⟨28896675252887, 3, [0, 3, 4, 8], 21⟩, ⟨22299643232919, 3, [0, 3, 5, 8], 36⟩
]

private theorem localIndexSound189 : checkSeedIndex localPlan189 localIndex189 = true :=
  index_of_summary_map localPlan189 (by decide +kernel)

private def localTags189 : Array Nat :=
  #[
  2969248110027757063383897408405693854028420031537414152, 393947197910353948327604342014483100414511645269354938400, 3831295851488197205775293375924106517505027481438654484, 393378453086084252594148249562103939884051204205217185833,
  4501768496800599000376152045404177440928872420400042007, 4118643150060188369397556852763152735944593176625221651, 393091105787889992871573201601319363206362719128536612911, 394426067599290672044405298300363301250103422714167037959,
  75669703040441038147589
]

private theorem localCoverage189 :
    indexedCliqueCoverage localPlan189 localIndex189 17901563169415 34976323890111 localTags189 = true := by decide +kernel

theorem localCovered189 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901563169415 x) (upper : packedSubset x 34976323890111)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan189 localIndex189 localIndexSound189
    localCoverage189 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows189 kept (equal rfl ▸ correct) noClique

private def localKeys190 : List Nat := []

private def localRows190 : List LiftReceipt := []

private theorem alignedRows190 :
    localRows190.map (fun row => row.record.core) = localKeys190 := by rfl

private def localPlan190 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch1[53]'(by decide), batch2[59]'(by decide), batch3[24]'(by decide), batch3[25]'(by decide), batch4[13]'(by decide), batch4[14]'(by decide),
  batch6[49]'(by decide), batch6[55]'(by decide), batch7[61]'(by decide), batch8[61]'(by decide), batch15[24]'(by decide), batch42[43]'(by decide),
  batch42[45]'(by decide), batch42[47]'(by decide)
]
  ears := #[]
  accepted := localKeys190.contains
  exactCore := true

private def localIndex190 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901558983255, 2, [0, 1, 2, 4, 9], 28⟩, ⟨17901559235159, 3, [0, 3, 5, 9], 44⟩, ⟨17901559499351, 3, [0, 3, 5], 27⟩, ⟨17901559499543, 3, [0, 3, 4, 5], 37⟩, ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩, ⟨17901563169367, 3, [0, 3, 5, 6], 22⟩,
  ⟨17901575750231, 3, [3, 5, 8], 26⟩, ⟨17901575752471, 3, [0, 6, 8, 9], 30⟩, ⟨17901592529495, 3, [0, 3, 5, 6], 26⟩, ⟨17901626081879, 2, [0, 1, 3, 5, 6], 23⟩, ⟨17903706458711, 2, [0, 3, 7, 9], 22⟩, ⟨17901563169399, 3, [0, 3, 8, 9], 41⟩,
  ⟨17901563169495, 3, [0, 2, 3, 9], 33⟩, ⟨17901563169623, 3, [0, 3, 5, 6], 26⟩
]

private theorem localIndexSound190 : checkSeedIndex localPlan190 localIndex190 = true :=
  index_of_summary_map localPlan190 (by decide +kernel)

private def localTags190 : Array Nat :=
  #[
  2490341791983227017628437837893518433516408450903965703, 293335162215965211120167493024622328465225733860818975, 392324846325287843217656370008127766034122314131702677508, 24181336793975970918435961090580326649867
]

private theorem localCoverage190 :
    indexedCliqueCoverage localPlan190 localIndex190 17901563169351 34976323890175 localTags190 = true := by decide +kernel

theorem localCovered190 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901563169351 x) (upper : packedSubset x 34976323890175)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan190 localIndex190 localIndexSound190
    localCoverage190 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows190 kept (equal rfl ▸ correct) noClique

private def localKeys191 : List Nat := []

private def localRows191 : List LiftReceipt := []

private theorem alignedRows191 :
    localRows191.map (fun row => row.record.core) = localKeys191 := by rfl

private def localPlan191 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  
]
  ears := #[]
  accepted := localKeys191.contains
  exactCore := true

private def localIndex191 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound191 : checkSeedIndex localPlan191 localIndex191 = true :=
  index_of_summary_map localPlan191 (by decide +kernel)

private def localTags191 : Array Nat :=
  #[
  46
]

private theorem localCoverage191 :
    indexedCliqueCoverage localPlan191 localIndex191 17901563173383 34976323893799 localTags191 = true := by decide +kernel

theorem localCovered191 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901563173383 x) (upper : packedSubset x 34976323893799)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan191 localIndex191 localIndexSound191
    localCoverage191 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows191 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8

namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys192 : List Nat := [17901563173399, 17901563435543, 17901596727831, 17901596989975, 17901630282263, 17903710657047, 17903710919191, 17903744211479, 17903744473623, 17910153107991, 17910153370135, 17910186662423, 17910186924567, 17912300591639, 17912300853783, 17912334146071, 17912334408215, 19001074801175, 19001075063319, 19001108355607, 19001108617751, 19003222284823, 19003222546967, 19003255839255, 19003256101399, 19009664735767, 19009664997911, 19009698290199, 19009698552343, 19011812219415, 19011812481559, 19011845773847, 19011846035991, 22299609684503, 22299609946647, 22299643238935, 22299643501079, 22301757168151, 22301757430295, 22301790722583, 22301790984727, 22308199619095, 22308199881239, 22308233173527, 22308233435671, 22310347102743, 22310347364887, 22310380657175, 22310380919319, 23399121312279, 23399121574423, 23399154866711, 23399155128855, 23401268795927, 23401269058071, 23401302350359, 23401302612503, 23407711246871, 23407711509015, 23407744801303, 23407745063447, 23409858730519, 23409858992663, 23409892284951, 23409892547095]

private def localRows192 : List LiftReceipt := [liftRows98[4]'(by decide), liftRows99[5]'(by decide), liftRows98[21]'(by decide), liftRows99[21]'(by decide), liftRows98[20]'(by decide), liftRows98[12]'(by decide), liftRows99[13]'(by decide), liftRows98[29]'(by decide), liftRows99[29]'(by decide), liftRows98[8]'(by decide), liftRows99[9]'(by decide), liftRows98[25]'(by decide), liftRows99[25]'(by decide), liftRows98[16]'(by decide), liftRows99[17]'(by decide), liftRows99[1]'(by decide), liftRows100[1]'(by decide), liftRows98[6]'(by decide), liftRows99[7]'(by decide), liftRows98[23]'(by decide), liftRows99[23]'(by decide), liftRows98[14]'(by decide), liftRows99[15]'(by decide), liftRows98[31]'(by decide), liftRows99[31]'(by decide), liftRows98[10]'(by decide), liftRows99[11]'(by decide), liftRows98[27]'(by decide), liftRows99[27]'(by decide), liftRows98[18]'(by decide), liftRows99[19]'(by decide), liftRows99[3]'(by decide), liftRows100[3]'(by decide), liftRows98[5]'(by decide), liftRows99[6]'(by decide), liftRows98[22]'(by decide), liftRows99[22]'(by decide), liftRows98[13]'(by decide), liftRows99[14]'(by decide), liftRows98[30]'(by decide), liftRows99[30]'(by decide), liftRows98[9]'(by decide), liftRows99[10]'(by decide), liftRows98[26]'(by decide), liftRows99[26]'(by decide), liftRows98[17]'(by decide), liftRows99[18]'(by decide), liftRows99[2]'(by decide), liftRows100[2]'(by decide), liftRows98[7]'(by decide), liftRows99[8]'(by decide), liftRows98[24]'(by decide), liftRows99[24]'(by decide), liftRows98[15]'(by decide), liftRows99[16]'(by decide), liftRows99[0]'(by decide), liftRows100[0]'(by decide), liftRows98[11]'(by decide), liftRows99[12]'(by decide), liftRows98[28]'(by decide), liftRows99[28]'(by decide), liftRows98[19]'(by decide), liftRows99[20]'(by decide), liftRows99[4]'(by decide), liftRows100[4]'(by decide)]

private theorem alignedRows192 :
    localRows192.map (fun row => row.record.core) = localKeys192 := by rfl

private def localPlan192 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[34]'(by decide), batch0[61]'(by decide), batch1[0]'(by decide), batch1[24]'(by decide), batch1[31]'(by decide), batch1[33]'(by decide),
  batch3[31]'(by decide), batch6[59]'(by decide), batch10[1]'(by decide), batch17[1]'(by decide), batch17[44]'(by decide), batch20[40]'(by decide),
  batch21[45]'(by decide), batch22[17]'(by decide), batch27[37]'(by decide), batch31[31]'(by decide), batch33[52]'(by decide), batch34[24]'(by decide),
  batch34[30]'(by decide), batch35[4]'(by decide), batch35[40]'(by decide), batch39[22]'(by decide), batch39[34]'(by decide), batch40[61]'(by decide),
  batch42[57]'(by decide), batch78[46]'(by decide), batch85[38]'(by decide), batch86[17]'(by decide), batch87[54]'(by decide)
]
  ears := #[]
  accepted := localKeys192.contains
  exactCore := true

private def localIndex192 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17918743036439, 3, [0, 3, 7, 9], 21⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨22299672592919, 2, [0, 2, 6, 7, 8], 14⟩, ⟨26699799478807, 3, [0, 4, 8], 17⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩,
  ⟨17901559503383, 2, [0, 3, 4, 5, 9], 26⟩, ⟨17901575756311, 3, [0, 3, 4, 6], 29⟩, ⟨17901659638295, 3, [0, 3, 4, 6], 25⟩, ⟨17903773567511, 3, [0, 4, 6, 9], 33⟩, ⟨17905853946391, 3, [0, 3, 7, 9], 41⟩, ⟨17910220210711, 3, [0, 3, 4, 6], 30⟩,
  ⟨17918739108375, 3, [0, 4, 7, 9], 31⟩, ⟨17920886327831, 3, [0, 4, 7, 9], 31⟩, ⟨18451314792983, 3, [0, 4, 8], 26⟩, ⟨19001137713687, 3, [0, 6, 8], 24⟩, ⟨20100582494743, 2, [0, 1, 4, 8, 9], 16⟩, ⟨20100615782935, 3, [0, 2, 8, 9], 18⟩,
  ⟨20100649339415, 3, [0, 3, 4, 6], 22⟩, ⟨20102729714199, 2, [0, 1, 4, 6, 7], 16⟩, ⟨20109176357399, 3, [0, 3, 4, 6], 26⟩, ⟨26697656451607, 3, [0, 4, 5, 8], 20⟩, ⟨26697685551639, 3, [0, 3, 6, 8], 20⟩, ⟨31095702700567, 3, [0, 3, 8], 17⟩,
  ⟨17901563181591, 3, [0, 3, 4, 6], 39⟩, ⟨20100586428951, 3, [0, 3, 4, 6], 30⟩, ⟨26697656195607, 3, [0, 6, 8], 15⟩, ⟨26697719110167, 3, [0, 4, 6, 8], 21⟩, ⟨27797163624983, 3, [0, 3, 8], 26⟩
]

private theorem localIndexSound192 : checkSeedIndex localPlan192 localIndex192 = true :=
  index_of_summary_map localPlan192 (by decide +kernel)

private def localTags192 : Array Nat :=
  #[
  3831295851486814617343983044943342565509482891107762189, 4118643150061577082921533410520980050874707749078958121, 3927078284404074089276327881040808407014652890666762287, 4501768496800599021540275865603984017826233099150360618,
  3735507572652208844854837341559284749984579713564872709, 4022860808109050470112238736586105241777978470639927336, 3831295851488197546057659900733771459230667193048825899, 4118643150061575041133870541436571967485144602933592105,
  3160818821781010681145973376573093244744686204352790575, 393665800384902928418281964150137366595621963661199212578, 3927078284404074068174510350563953651092925224686653441, 4501768496800599021524700321907142277439165775013937194,
  4022860717232131899340704835549972996287345833989050390, 392797832009724038896020415723426903937069358886415171627, 3831295851486814617344305904628409486257300822385688619, 4118643150061575041222139588031664037170163040530333737,
  3927078284404074089281520177892089661278751538237800495, 4501768496800599021535083568745449190197702602821140522, 1825833625995928472795894474222646836683003153751937029, 4118643150060188369397556847851211903877053527262560280,
  4124598769366117290843098815313161312839935740565848111, 4501768496800599000376152045404252409644660459073503279, 4501768587319325802921730030797068441686521447843565573, 4022860717232131899340382847367515256926949492231507973,
  394330327550589927754378762433683905876744581696923303979, 4118643150060188369397556852777659845777716952410554411, 4124575385339919996396407556355837557163716066291286063, 3256601254607680139049466885754886142654825299636977711,
  3933029610013728848188333514234020666948086636879544359, 3735507663306125748405279359758501682328863878788349994, 4022860808042148574799013788101170476154255447064903720, 3160818912656544642904519766121297610370917472331038763,
  393857371005822477603258837326455368913232611512404082722, 3262542349707257892600616034176025112560826175959203881, 3933029609656916925011842276318848946356311356080652327, 392324859478780280832576571568546994529877536408452399146,
  17695534092295
]

private theorem localCoverage192 :
    indexedCliqueCoverage localPlan192 localIndex192 17901563173399 34976323893783 localTags192 = true := by decide +kernel

theorem localCovered192 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901563173399 x) (upper : packedSubset x 34976323893783)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan192 localIndex192 localIndexSound192
    localCoverage192 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows192 kept (equal rfl ▸ correct) noClique

private def localKeys193 : List Nat := [17901563173431, 17901563435575, 17901596727863, 17901596990007, 17903710657079, 17903710919223, 17903744211511, 17903744473655, 17910153108023, 17910153370167, 17910186662455, 17910186924599, 17912300591671, 17912300853815, 17912334146103, 17912334408247, 19001074801207, 19001075063351, 19001108355639, 19001108617783, 19003222284855, 19003222546999, 19003255839287, 19003256101431, 19009664735799, 19009664997943, 19009698290231, 19009698552375, 19011812219447, 19011812481591, 19011845773879, 19011846036023, 22299609684535, 22299609946679, 22299643238967, 22299643501111, 22301757168183, 22301757430327, 22301790722615, 22301790984759, 22308199619127, 22308199881271, 22308233173559, 22308233435703, 22310347102775, 22310347364919, 22310380657207, 22310380919351, 23399121312311, 23399121574455, 23399154866743, 23399155128887, 23401268795959, 23401269058103, 23401302350391, 23401302612535, 23407711246903, 23407711509047, 23407744801335, 23407745063479, 23409858730551, 23409858992695, 23409892284983, 23409892547127]

private def localRows193 : List LiftReceipt := [liftRows100[5]'(by decide), liftRows101[5]'(by decide), liftRows100[21]'(by decide), liftRows101[21]'(by decide), liftRows100[13]'(by decide), liftRows101[13]'(by decide), liftRows100[29]'(by decide), liftRows101[29]'(by decide), liftRows100[9]'(by decide), liftRows101[9]'(by decide), liftRows100[25]'(by decide), liftRows101[25]'(by decide), liftRows100[17]'(by decide), liftRows101[17]'(by decide), liftRows101[1]'(by decide), liftRows102[1]'(by decide), liftRows100[7]'(by decide), liftRows101[7]'(by decide), liftRows100[23]'(by decide), liftRows101[23]'(by decide), liftRows100[15]'(by decide), liftRows101[15]'(by decide), liftRows100[31]'(by decide), liftRows101[31]'(by decide), liftRows100[11]'(by decide), liftRows101[11]'(by decide), liftRows100[27]'(by decide), liftRows101[27]'(by decide), liftRows100[19]'(by decide), liftRows101[19]'(by decide), liftRows101[3]'(by decide), liftRows102[3]'(by decide), liftRows100[6]'(by decide), liftRows101[6]'(by decide), liftRows100[22]'(by decide), liftRows101[22]'(by decide), liftRows100[14]'(by decide), liftRows101[14]'(by decide), liftRows100[30]'(by decide), liftRows101[30]'(by decide), liftRows100[10]'(by decide), liftRows101[10]'(by decide), liftRows100[26]'(by decide), liftRows101[26]'(by decide), liftRows100[18]'(by decide), liftRows101[18]'(by decide), liftRows101[2]'(by decide), liftRows102[2]'(by decide), liftRows100[8]'(by decide), liftRows101[8]'(by decide), liftRows100[24]'(by decide), liftRows101[24]'(by decide), liftRows100[16]'(by decide), liftRows101[16]'(by decide), liftRows101[0]'(by decide), liftRows102[0]'(by decide), liftRows100[12]'(by decide), liftRows101[12]'(by decide), liftRows100[28]'(by decide), liftRows101[28]'(by decide), liftRows100[20]'(by decide), liftRows101[20]'(by decide), liftRows101[4]'(by decide), liftRows102[4]'(by decide)]

private theorem alignedRows193 :
    localRows193.map (fun row => row.record.core) = localKeys193 := by rfl

private def localPlan193 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[34]'(by decide), batch0[61]'(by decide), batch1[0]'(by decide), batch1[31]'(by decide), batch1[33]'(by decide), batch1[52]'(by decide),
  batch3[22]'(by decide), batch6[59]'(by decide), batch8[63]'(by decide), batch9[32]'(by decide), batch17[44]'(by decide), batch21[25]'(by decide),
  batch27[31]'(by decide), batch33[52]'(by decide), batch33[57]'(by decide), batch35[4]'(by decide), batch35[40]'(by decide), batch38[61]'(by decide)
]
  ears := #[]
  accepted := localKeys193.contains
  exactCore := true

private def localIndex193 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17918743036439, 3, [0, 3, 7, 9], 21⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨26699799478807, 3, [0, 4, 8], 17⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17901558983223, 3, [0, 1, 4, 9], 35⟩,
  ⟨17901559499319, 2, [0, 3, 4, 5, 9], 26⟩, ⟨17901575756311, 3, [0, 3, 4, 6], 29⟩, ⟨17901626083895, 3, [0, 3, 4, 6], 25⟩, ⟨17901630276151, 3, [0, 6, 8, 9], 30⟩, ⟨17905853946391, 3, [0, 3, 7, 9], 41⟩, ⟨17918738844215, 3, [0, 3, 6, 7], 25⟩,
  ⟨18451314788919, 2, [0, 1, 4, 8, 9], 18⟩, ⟨20100582494743, 2, [0, 1, 4, 8, 9], 16⟩, ⟨20100586422839, 3, [6, 8, 9], 20⟩, ⟨20102729714199, 2, [0, 1, 4, 6, 7], 16⟩, ⟨20109176357399, 3, [0, 3, 4, 6], 26⟩, ⟨26697651999287, 3, [0, 8, 9], 24⟩
]

private theorem localIndexSound193 : checkSeedIndex localPlan193 localIndex193 = true :=
  index_of_summary_map localPlan193 (by decide +kernel)

private def localTags193 : Array Nat :=
  #[
  3831295851486814617343983044943342565509482891107762189, 4118643150061573339784343499046672821962146358267346985, 3927078284404074089276327722571185083789752340399063087, 4501768496800599021509122005224612537790431052654379050,
  3735507572652208844854838133838491930307980473420943364, 4022860807997551167790355593077242748465018646922068008, 3831295851488200948870944120247225682382231685265555499, 4118643150061573339716843639885719822983576947763314729,
  2969248200993885782038514079367058418080063522188034095, 4501768587586934745304097508495421944673082229387231264, 393474236980769375389550709261154777915322354125125849105, 392702051038421301708248815282453002341877204146668572674,
  392516424344703998610525952635979533257351341537317425166, 4124592923359567967231425995651009284411095311966015498, 393761584188511810225978998635085004413610257189004443695, 4501768587297025057723199407655457607128653530075893772,
  393474238441981103032872728334033533608624556365409357828, 3160818821779622307883271846162133219791313286743068674, 393570022245903574118684205256691215765657897317947605026, 3262555503177391359461948670806918348137785780880408617,
  3933025225129704187104556962894652564970266433233092647, 3070992099045216835762891468961589431272209206326525994, 393947203665374840829335742214212653577437326296429494305, 393378453086374163281427700941542716077843824001285689357,
  393570003246382288816878768749627437694807745338544685090, 393282670653546105811593767221399652580128322966103130153, 4501768496800599000376152045404177440928872420400041984, 4501768587586934745304097508495497005621447264507203601,
  392702051038419920842372696095328944553712240801149161489, 392702051038421301708248815282453002343022543268767268907, 4118643150060188369397556847851211905024081546732900365, 4124592923359567967231426000570203596462036934473089071,
  4501768496800599000376152045404252428090841569944469551, 4501768587297025057723199407655532668073359390232219652, 1395519285869560451158158700509784294887428
]

private theorem localCoverage193 :
    indexedCliqueCoverage localPlan193 localIndex193 17901563173431 34976323893815 localTags193 = true := by decide +kernel

theorem localCovered193 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901563173431 x) (upper : packedSubset x 34976323893815)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan193 localIndex193 localIndexSound193
    localCoverage193 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows193 kept (equal rfl ▸ correct) noClique

private def localKeys194 : List Nat := []

private def localRows194 : List LiftReceipt := []

private theorem alignedRows194 :
    localRows194.map (fun row => row.record.core) = localKeys194 := by rfl

private def localPlan194 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch4[27]'(by decide)
]
  ears := #[]
  accepted := localKeys194.contains
  exactCore := true

private def localIndex194 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901563173391, 3, [4, 6, 8, 9], 44⟩
]

private theorem localIndexSound194 : checkSeedIndex localPlan194 localIndex194 = true :=
  index_of_summary_map localPlan194 (by decide +kernel)

private def localTags194 : Array Nat :=
  #[
  4096
]

private theorem localCoverage194 :
    indexedCliqueCoverage localPlan194 localIndex194 17901563173391 34976323893823 localTags194 = true := by decide +kernel

theorem localCovered194 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901563173391 x) (upper : packedSubset x 34976323893823)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan194 localIndex194 localIndexSound194
    localCoverage194 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows194 kept (equal rfl ▸ correct) noClique

private def localKeys195 : List Nat := []

private def localRows195 : List LiftReceipt := []

private theorem alignedRows195 :
    localRows195.map (fun row => row.record.core) = localKeys195 := by rfl

private def localPlan195 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[61]'(by decide), batch1[0]'(by decide), batch1[52]'(by decide), batch1[56]'(by decide), batch3[22]'(by decide), batch3[25]'(by decide),
  batch4[16]'(by decide), batch6[55]'(by decide), batch9[32]'(by decide), batch10[2]'(by decide), batch15[20]'(by decide), batch15[28]'(by decide),
  batch17[43]'(by decide), batch20[6]'(by decide), batch27[37]'(by decide), batch36[61]'(by decide), batch42[46]'(by decide), batch42[53]'(by decide),
  batch43[30]'(by decide), batch47[2]'(by decide), batch47[43]'(by decide), batch60[32]'(by decide), batch62[8]'(by decide), batch75[35]'(by decide),
  batch78[38]'(by decide)
]
  ears := #[]
  accepted := localKeys195.contains
  exactCore := true

private def localIndex195 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17918743036439, 3, [0, 3, 7, 9], 21⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨17901558983223, 3, [0, 1, 4, 9], 35⟩, ⟨17901558983447, 3, [0, 1, 4, 9], 38⟩, ⟨17901559499319, 2, [0, 3, 4, 5, 9], 26⟩, ⟨17901559499543, 3, [0, 3, 4, 5], 37⟩,
  ⟨17901563169551, 2, [1, 6, 8, 9], 31⟩, ⟨17901575752471, 3, [0, 6, 8, 9], 30⟩, ⟨17901630276151, 3, [0, 6, 8, 9], 30⟩, ⟨17901659640343, 3, [0, 6, 8, 9], 30⟩, ⟨17903706456887, 3, [0, 3, 4, 9], 29⟩, ⟨17903706458903, 3, [0, 4, 7, 9], 32⟩,
  ⟨17905853944599, 3, [0, 3, 7, 9], 29⟩, ⟨17910153102103, 3, [0, 3, 6, 9], 20⟩, ⟨18451314792983, 3, [0, 4, 8], 26⟩, ⟨22299609678615, 3, [0, 3, 9], 23⟩, ⟨17901563169591, 3, [0, 3, 8, 9], 24⟩, ⟨17901563173655, 3, [0, 3, 4, 9], 16⟩,
  ⟨17901563433751, 3, [0, 5, 8, 9], 32⟩, ⟨17901592533783, 3, [0, 3, 8, 9], 18⟩, ⟨17901626088215, 3, [0, 3, 4, 9], 31⟩, ⟨17910182464279, 3, [0, 3, 6, 9], 22⟩, ⟨17918738848535, 3, [0, 3, 7, 9], 37⟩, ⟨19001074797335, 3, [0, 3, 9], 23⟩,
  ⟨20100582234903, 3, [0, 4, 8, 9], 21⟩
]

private theorem localIndexSound195 : checkSeedIndex localPlan195 localIndex195 = true :=
  index_of_summary_map localPlan195 (by decide +kernel)

private def localTags195 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 392324865325255149208175865332516580788890194359613521953, 3160818821779622329125281787958956760954062426008387618, 392420656435972176615646462916189750227844566075050491938,
  2394559359065967566777465155312559479957636818332749836, 393091107249436233373120891513945590920921374656789676058, 75669697692480905154567
]

private theorem localCoverage195 :
    indexedCliqueCoverage localPlan195 localIndex195 17901563173639 34976323894079 localTags195 = true := by decide +kernel

theorem localCovered195 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901563173639 x) (upper : packedSubset x 34976323894079)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan195 localIndex195 localIndexSound195
    localCoverage195 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows195 kept (equal rfl ▸ correct) noClique

private def localKeys196 : List Nat := []

private def localRows196 : List LiftReceipt := []

private theorem alignedRows196 :
    localRows196.map (fun row => row.record.core) = localKeys196 := by rfl

private def localPlan196 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch3[2]'(by decide), batch3[30]'(by decide), batch4[15]'(by decide), batch6[57]'(by decide), batch42[44]'(by decide), batch42[52]'(by decide),
  batch42[56]'(by decide), batch47[1]'(by decide)
]
  ears := #[]
  accepted := localKeys196.contains
  exactCore := true

private def localIndex196 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901559239319, 2, [0, 3, 4, 5, 9], 27⟩, ⟨17901559501463, 3, [0, 3, 5, 9], 33⟩, ⟨17901563169423, 3, [6, 8, 9], 43⟩, ⟨17901575754391, 3, [0, 8, 9], 28⟩, ⟨17901563169463, 3, [0, 3, 8, 9], 47⟩, ⟨17901563173527, 3, [0, 3, 4, 9], 25⟩,
  ⟨17901563179671, 3, [0, 3, 4], 33⟩, ⟨17901592533655, 3, [0, 3, 8, 9], 32⟩
]

private theorem localIndexSound196 : checkSeedIndex localPlan196 localIndex196 = true :=
  index_of_summary_map localPlan196 (by decide +kernel)

private def localTags196 : Array Nat :=
  #[
  392995318879568594944974895833852699938302624552376795144, 8086226830096548515055512129539
]

private theorem localCoverage196 :
    indexedCliqueCoverage localPlan196 localIndex196 17901563173511 34976323894207 localTags196 = true := by decide +kernel

theorem localCovered196 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901563173511 x) (upper : packedSubset x 34976323894207)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan196 localIndex196 localIndexSound196
    localCoverage196 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows196 kept (equal rfl ▸ correct) noClique

private def localKeys197 : List Nat := []

private def localRows197 : List LiftReceipt := []

private theorem alignedRows197 :
    localRows197.map (fun row => row.record.core) = localKeys197 := by rfl

private def localPlan197 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch4[13]'(by decide), batch4[22]'(by decide)
]
  ears := #[]
  accepted := localKeys197.contains
  exactCore := true

private def localIndex197 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩, ⟨17901563171415, 3, [0, 3, 8, 9], 36⟩
]

private theorem localIndexSound197 : checkSeedIndex localPlan197 localIndex197 = true :=
  index_of_summary_map localPlan197 (by decide +kernel)

private def localTags197 : Array Nat :=
  #[
  392324846234901528089270497209585519353093863668189757447, 8086224412188427373495221157896
]

private theorem localCoverage197 :
    indexedCliqueCoverage localPlan197 localIndex197 17901563173447 34976323894271 localTags197 = true := by decide +kernel

theorem localCovered197 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901563173447 x) (upper : packedSubset x 34976323894271)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan197 localIndex197 localIndexSound197
    localCoverage197 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows197 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8

namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys198 : List Nat := [17901563168271, 17901563168279]

private def localRows198 : List LiftReceipt := [liftRows102[6]'(by decide), liftRows102[5]'(by decide)]

private theorem alignedRows198 :
    localRows198.map (fun row => row.record.core) = localKeys198 := by rfl

private def localPlan198 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[52]'(by decide), batch0[55]'(by decide), batch0[60]'(by decide), batch0[61]'(by decide), batch1[11]'(by decide), batch1[20]'(by decide),
  batch1[23]'(by decide), batch1[40]'(by decide), batch3[0]'(by decide), batch3[6]'(by decide), batch3[26]'(by decide), batch3[56]'(by decide),
  batch3[59]'(by decide), batch4[3]'(by decide), batch4[4]'(by decide), batch4[5]'(by decide), batch4[6]'(by decide), batch4[7]'(by decide),
  batch4[8]'(by decide), batch4[9]'(by decide), batch4[10]'(by decide), batch4[11]'(by decide), batch4[13]'(by decide), batch4[15]'(by decide),
  batch4[16]'(by decide), batch4[17]'(by decide), batch4[18]'(by decide), batch4[22]'(by decide), batch4[23]'(by decide), batch4[24]'(by decide),
  batch4[25]'(by decide), batch4[26]'(by decide), batch4[35]'(by decide), batch4[36]'(by decide), batch5[18]'(by decide), batch5[19]'(by decide),
  batch5[33]'(by decide), batch6[56]'(by decide), batch7[37]'(by decide), batch7[38]'(by decide), batch8[0]'(by decide), batch8[37]'(by decide),
  batch8[38]'(by decide), batch9[35]'(by decide), batch9[36]'(by decide), batch15[29]'(by decide), batch16[19]'(by decide), batch16[20]'(by decide),
  batch17[39]'(by decide), batch19[34]'(by decide), batch20[7]'(by decide), batch27[33]'(by decide), batch30[25]'(by decide), batch30[56]'(by decide),
  batch33[60]'(by decide), batch36[62]'(by decide), batch38[59]'(by decide), batch39[17]'(by decide), batch42[39]'(by decide), batch42[40]'(by decide),
  batch42[41]'(by decide), batch42[42]'(by decide), batch42[49]'(by decide), batch42[54]'(by decide)
]
  ears := #[]
  accepted := localKeys198.contains
  exactCore := true

private def localIndex198 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17905858134543, 3, [3, 8, 9], 24⟩, ⟨17910153101839, 3, [2, 6, 9], 20⟩, ⟨17918743036431, 3, [8, 9], 22⟩, ⟨17918743036439, 3, [0, 3, 7, 9], 21⟩, ⟨18451318981135, 3, [1, 4, 8], 24⟩, ⟨20100586422799, 3, [6, 8, 9], 21⟩,
  ⟨22299609678351, 3, [2, 3, 8], 24⟩, ⟨17901558974007, 3, [0, 3, 4, 6], 32⟩, ⟨17901559238167, 3, [1, 4, 9], 28⟩, ⟨17901559243415, 2, [3, 4, 5, 6, 7], 27⟩, ⟨17901559498263, 3, [3, 5, 9], 33⟩, ⟨17901563167327, 3, [1, 8, 9], 33⟩,
  ⟨17901563167391, 3, [1, 8, 9], 33⟩, ⟨17901563167631, 3, [1, 3, 5, 6], 35⟩, ⟨17901563168287, 3, [6, 8, 9], 30⟩, ⟨17901563168303, 2, [1, 4, 6, 8, 9], 29⟩, ⟨17901563168335, 3, [1, 3, 4, 8], 30⟩, ⟨17901563168343, 3, [4, 8, 9], 30⟩,
  ⟨17901563168399, 3, [3, 8, 9], 32⟩, ⟨17901563168407, 3, [0, 2, 3, 9], 28⟩, ⟨17901563168527, 3, [1, 3, 8, 9], 34⟩, ⟨17901563168535, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩, ⟨17901563169423, 3, [6, 8, 9], 43⟩,
  ⟨17901563169551, 2, [1, 6, 8, 9], 31⟩, ⟨17901563170319, 3, [4, 6, 8, 9], 38⟩, ⟨17901563170327, 3, [0, 2, 4, 9], 20⟩, ⟨17901563171415, 3, [0, 3, 8, 9], 36⟩, ⟨17901563171471, 3, [6, 8, 9], 37⟩, ⟨17901563171599, 3, [6, 8, 9], 32⟩,
  ⟨17901563172367, 3, [4, 6, 8, 9], 36⟩, ⟨17901563172375, 3, [3, 4, 6, 8], 35⟩, ⟨17901563176463, 2, [0, 1, 3, 4, 8], 28⟩, ⟨17901563176471, 3, [0, 2, 4, 9], 28⟩, ⟨17901563430415, 3, [1, 4, 8, 9], 35⟩, ⟨17901563430423, 2, [4, 6, 8, 9], 27⟩,
  ⟨17901563692559, 2, [1, 3, 5, 8], 26⟩, ⟨17901575753239, 3, [4, 6, 8], 30⟩, ⟨17901579945487, 3, [6, 8, 9], 30⟩, ⟨17901579945495, 3, [3, 6, 8], 25⟩, ⟨17901592530455, 3, [6, 8, 9], 32⟩, ⟨17901596722703, 3, [6, 8, 9], 30⟩,
  ⟨17901596722711, 2, [0, 4, 6, 8, 9], 24⟩, ⟨17901630277135, 3, [3, 4, 6, 8], 25⟩, ⟨17901630277143, 3, [3, 4, 6, 8], 24⟩, ⟨17903706459671, 3, [4, 6, 9], 28⟩, ⟨17903710651919, 2, [1, 2, 4, 6, 9], 22⟩, ⟨17903710651927, 2, [0, 2, 4, 6, 9], 22⟩,
  ⟨17905853941271, 3, [3, 7, 9], 24⟩, ⟨17910148910615, 3, [4, 6, 7], 22⟩, ⟨17910153102871, 3, [4, 6, 7], 28⟩, ⟨18451314787863, 3, [0, 4, 8], 24⟩, ⟨19001070601751, 3, [2, 3, 8], 21⟩, ⟨19001074796047, 2, [1, 2, 6, 8, 9], 17⟩,
  ⟨20100586423831, 3, [2, 4, 6], 21⟩, ⟨22299609679383, 2, [2, 4, 6, 8], 15⟩, ⟨26697651996183, 3, [6, 7, 8], 15⟩, ⟨26697656190479, 2, [1, 2, 6, 8, 9], 14⟩, ⟨17901563168463, 3, [1, 2, 6, 9], 34⟩, ⟨17901563168343, 3, [3, 8, 9], 40⟩,
  ⟨17901563168535, 2, [0, 4, 6, 8, 9], 31⟩, ⟨17901563168591, 3, [1, 2, 6, 9], 34⟩, ⟨17901563170455, 3, [0, 4, 6], 35⟩, ⟨17901563178519, 3, [0, 4, 6], 37⟩
]

private theorem localIndexSound198 : checkSeedIndex localPlan198 localIndex198 = true :=
  index_of_summary_map localPlan198 (by decide +kernel)

private def localTags198 : Array Nat :=
  #[
  1819864762097626364784643439009141756063592405925625867, 4118643150060188369397556847851211903877053527262560280, 396347709965612453440177342733068264262664797636563304495, 2394559359065967566777140790246541000044209549840355367,
  397778442517538177685684720622764343723305100856499568666, 395773015368644114960251665607057296327961581534681829382, 772321863027560281365430373142990490353298541838864418, 394042921882649576459055312376828619864224458745858752515,
  383128269899792572193435842929360093260391300328525836, 287354698631051541200795572496358942214639142613090350, 395288135801259728626023135869939384348576231275174428676, 395006757276465953518484826732949108619961320044111269918,
  395198313373067640302167947291625210007881634195758645251, 766258001078214300603936454118387895353971798121644133, 3065036388862362857052744223633632370134420816694345731, 392995403737629688856133770255279877570751205476604182561,
  394527897726496120508238307601188406575756000256464195609, 394432112370687090461882156295964702244895173255960461315, 6892969898361990147139239673859
]

private theorem localCoverage198 :
    indexedCliqueCoverage localPlan198 localIndex198 17901563168263 34976323895295 localTags198 = true := by decide +kernel

theorem localCovered198 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901563168263 x) (upper : packedSubset x 34976323895295)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan198 localIndex198 localIndexSound198
    localCoverage198 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows198 kept (equal rfl ▸ correct) noClique

private def localKeys199 : List Nat := [17901563298327, 17901563298359, 17901563298455, 17901563298583, 17901563306519, 17901563560471, 17901563560727, 17901563822615, 17901596852759, 17901596853015, 17901597114903, 17901597115159]

private def localRows199 : List LiftReceipt := [liftRows102[7]'(by decide), liftRows102[13]'(by decide), liftRows102[18]'(by decide), liftRows102[14]'(by decide), liftRows102[12]'(by decide), liftRows102[10]'(by decide), liftRows102[16]'(by decide), liftRows102[9]'(by decide), liftRows102[8]'(by decide), liftRows102[15]'(by decide), liftRows102[11]'(by decide), liftRows102[17]'(by decide)]

private theorem alignedRows199 :
    localRows199.map (fun row => row.record.core) = localKeys199 := by rfl

private def localPlan199 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[23]'(by decide), batch0[30]'(by decide), batch0[34]'(by decide), batch0[51]'(by decide), batch0[52]'(by decide), batch0[54]'(by decide),
  batch0[55]'(by decide), batch0[60]'(by decide), batch0[61]'(by decide), batch1[0]'(by decide), batch1[11]'(by decide), batch1[20]'(by decide),
  batch3[6]'(by decide), batch3[18]'(by decide), batch3[33]'(by decide), batch4[28]'(by decide), batch4[31]'(by decide), batch4[34]'(by decide),
  batch5[2]'(by decide), batch5[3]'(by decide), batch5[4]'(by decide), batch5[5]'(by decide), batch5[6]'(by decide), batch5[7]'(by decide),
  batch5[12]'(by decide), batch5[13]'(by decide), batch5[25]'(by decide), batch5[26]'(by decide), batch5[41]'(by decide), batch6[60]'(by decide),
  batch7[14]'(by decide), batch7[26]'(by decide), batch7[45]'(by decide), batch7[46]'(by decide), batch8[19]'(by decide), batch8[44]'(by decide),
  batch9[16]'(by decide), batch9[17]'(by decide), batch9[18]'(by decide), batch9[29]'(by decide), batch9[42]'(by decide), batch9[43]'(by decide),
  batch15[20]'(by decide), batch15[54]'(by decide), batch16[18]'(by decide), batch16[23]'(by decide), batch16[27]'(by decide), batch16[28]'(by decide),
  batch17[56]'(by decide), batch17[58]'(by decide), batch17[62]'(by decide), batch18[7]'(by decide), batch18[10]'(by decide), batch20[8]'(by decide),
  batch20[11]'(by decide), batch27[56]'(by decide), batch28[5]'(by decide), batch28[7]'(by decide), batch28[10]'(by decide), batch28[13]'(by decide),
  batch28[42]'(by decide), batch30[36]'(by decide), batch30[39]'(by decide), batch30[48]'(by decide), batch30[60]'(by decide), batch30[61]'(by decide),
  batch33[41]'(by decide), batch33[43]'(by decide), batch33[46]'(by decide), batch33[51]'(by decide), batch33[55]'(by decide), batch33[56]'(by decide),
  batch33[59]'(by decide), batch33[62]'(by decide), batch36[55]'(by decide), batch36[61]'(by decide), batch37[1]'(by decide), batch39[8]'(by decide),
  batch39[14]'(by decide), batch39[16]'(by decide), batch39[20]'(by decide), batch42[34]'(by decide), batch43[9]'(by decide), batch43[10]'(by decide),
  batch43[11]'(by decide), batch43[12]'(by decide), batch43[13]'(by decide), batch43[19]'(by decide), batch43[20]'(by decide), batch43[29]'(by decide),
  batch43[37]'(by decide), batch43[39]'(by decide), batch43[45]'(by decide), batch43[46]'(by decide), batch43[47]'(by decide), batch43[48]'(by decide),
  batch43[51]'(by decide), batch43[53]'(by decide), batch47[12]'(by decide), batch47[15]'(by decide), batch99[8]'(by decide)
]
  ears := #[]
  accepted := localKeys199.contains
  exactCore := true

private def localIndex199 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901563298319, 3, [5, 6, 9], 15⟩, ⟨17901592535575, 2, [0, 1, 3, 4, 6], 23⟩, ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17905853948439, 3, [0, 1, 4, 7], 22⟩, ⟨17905858134543, 3, [3, 8, 9], 24⟩, ⟨17910149431831, 3, [5, 6, 7, 9], 25⟩,
  ⟨17910153101839, 3, [2, 6, 9], 20⟩, ⟨17918743036431, 3, [8, 9], 22⟩, ⟨17918743036439, 3, [0, 3, 7, 9], 21⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨18451318981135, 3, [1, 4, 8], 24⟩, ⟨20100586422799, 3, [6, 8, 9], 21⟩,
  ⟨17901559243415, 2, [3, 4, 5, 6, 7], 27⟩, ⟨17901559366295, 3, [3, 4, 5, 7], 29⟩, ⟨17901559505559, 2, [3, 4, 5, 6, 7], 26⟩, ⟨17901563175455, 3, [1, 3, 4, 8], 31⟩, ⟨17901563175511, 2, [4, 6, 8, 9], 28⟩, ⟨17901563175703, 2, [0, 3, 4, 8, 9], 28⟩,
  ⟨17901563298335, 3, [0, 3, 4, 9], 26⟩, ⟨17901563298351, 3, [5, 8, 9], 32⟩, ⟨17901563298383, 3, [1, 8, 9], 35⟩, ⟨17901563298391, 3, [0, 3, 5, 9], 29⟩, ⟨17901563298447, 3, [5, 8, 9], 33⟩, ⟨17901563298575, 3, [1, 5, 8, 9], 39⟩,
  ⟨17901563306511, 2, [1, 3, 4, 8, 9], 28⟩, ⟨17901563429407, 3, [4, 8, 9], 32⟩, ⟨17901563560463, 3, [5, 8, 9], 30⟩, ⟨17901563691551, 2, [1, 5, 8, 9], 26⟩, ⟨17901563822607, 2, [1, 3, 5, 8, 9], 26⟩, ⟨17901575758471, 2, [0, 1, 3, 4, 6], 25⟩,
  ⟨17901575881367, 3, [0, 5, 9], 26⟩, ⟨17901576274711, 3, [0, 5, 8, 9], 30⟩, ⟨17901580075535, 2, [1, 6, 8, 9], 25⟩, ⟨17901580075543, 2, [0, 3, 4, 8, 9], 25⟩, ⟨17901592658583, 3, [0, 3, 5, 9], 35⟩, ⟨17901596852751, 3, [5, 8, 9], 28⟩,
  ⟨17901626212919, 3, [0, 8, 9], 26⟩, ⟨17901626213015, 2, [3, 4, 5, 6, 9], 23⟩, ⟨17901626213143, 3, [0, 8, 9], 26⟩, ⟨17901626737175, 3, [0, 8, 9], 30⟩, ⟨17901630407183, 2, [4, 5, 6, 8, 9], 23⟩, ⟨17901630407191, 3, [0, 3, 8, 9], 24⟩,
  ⟨17903706456887, 3, [0, 3, 4, 9], 29⟩, ⟨17903706587799, 3, [3, 4, 5, 9], 29⟩, ⟨17903710651159, 3, [0, 6, 7, 9], 33⟩, ⟨17903710659095, 3, [0, 4, 9], 24⟩, ⟨17903710781967, 2, [0, 1, 8, 9], 22⟩, ⟨17903710781975, 3, [0, 5, 6, 9], 40⟩,
  ⟨17905854202423, 3, [0, 5, 7, 9], 39⟩, ⟨17905854202647, 3, [0, 5, 7, 9], 37⟩, ⟨17905854333463, 3, [0, 5, 7, 9], 33⟩, ⟨17905858134807, 3, [0, 3, 5, 9], 41⟩, ⟨17905858265623, 3, [0, 3, 5, 9], 39⟩, ⟨17910153110039, 3, [0, 4, 6], 26⟩,
  ⟨17910153232919, 3, [0, 6, 7, 9], 32⟩, ⟨18451314918039, 2, [0, 2, 3, 4, 5], 18⟩, ⟨18451318981175, 2, [0, 2, 6, 8, 9], 18⟩, ⟨18451318981399, 3, [0, 8, 9], 28⟩, ⟨18451318989335, 2, [0, 2, 4, 6, 8], 18⟩, ⟨18451319112215, 3, [0, 8, 9], 19⟩,
  ⟨18451348472343, 3, [5, 8, 9], 23⟩, ⟨19001070731831, 3, [0, 3, 5, 7], 27⟩, ⟨19001070732055, 3, [0, 3, 5, 9], 33⟩, ⟨19001070993943, 3, [0, 5, 7], 21⟩, ⟨19001074926095, 2, [3, 5, 8, 9], 17⟩, ⟨19001074926103, 3, [0, 3, 5], 23⟩,
  ⟨20100582359607, 3, [0, 4, 7, 8], 30⟩, ⟨20100582359703, 3, [3, 7, 8], 23⟩, ⟨20100582367767, 3, [0, 4, 8, 9], 17⟩, ⟨20100582490903, 3, [4, 7, 8], 18⟩, ⟨20100582621719, 3, [4, 7, 8], 18⟩, ⟨20100582752791, 3, [0, 5, 7], 17⟩,
  ⟨20100586423063, 3, [0, 3, 8], 17⟩, ⟨20100586553879, 3, [4, 7, 8], 18⟩, ⟨22299605623319, 3, [4, 5, 7, 8], 16⟩, ⟨22299609678615, 3, [0, 3, 9], 23⟩, ⟨22299609809431, 3, [0, 5, 7, 8], 17⟩, ⟨26697652257559, 3, [5, 8, 9], 16⟩,
  ⟨26697656189495, 3, [6, 8, 9], 17⟩, ⟨26697656189719, 3, [0, 6, 8], 15⟩, ⟨26697656320535, 3, [0, 3, 8], 17⟩, ⟨17901559759671, 2, [0, 1, 3, 5, 9], 27⟩, ⟨17901563298423, 2, [0, 3, 5, 9], 30⟩, ⟨17901563298487, 3, [0, 3, 8, 9], 47⟩,
  ⟨17901563298519, 3, [3, 5, 8, 9], 33⟩, ⟨17901563298615, 3, [0, 5, 6, 9], 20⟩, ⟨17901563298711, 3, [0, 3, 5, 9], 41⟩, ⟨17901563306551, 2, [0, 3, 4, 8, 9], 29⟩, ⟨17901563306647, 3, [0, 4, 9], 15⟩, ⟨17901563429687, 3, [0, 5, 8, 9], 24⟩,
  ⟨17901563560503, 3, [0, 5, 8, 9], 24⟩, ⟨17901563568663, 3, [0, 4, 6, 7], 26⟩, ⟨17901563822647, 3, [0, 3, 8, 9], 29⟩, ⟨17901563822743, 3, [0, 3, 5, 9], 31⟩, ⟨17901563822871, 3, [0, 3, 5, 9], 25⟩, ⟨17901563830807, 3, [0, 3, 5, 9], 26⟩,
  ⟨17901563953943, 3, [0, 3, 5, 9], 39⟩, ⟨17901564084759, 3, [0, 3, 5, 9], 27⟩, ⟨17901596852791, 3, [0, 5, 8, 9], 20⟩, ⟨17901597377047, 3, [0, 3, 5, 9], 31⟩, ⟨20100619977239, 3, [0, 3, 6, 8], 30⟩
]

private theorem localIndexSound199 : checkSeedIndex localPlan199 localIndex199 = true :=
  index_of_summary_map localPlan199 (by decide +kernel)

private def localTags199 : Array Nat :=
  #[
  2394559359065967566777140790297240270102682377398976518, 399981404857532892919574844474292913174757038344638496794, 3065036388863762119532921020978727119333010493682552908, 398550714689801383748761677855068216587265918276512907297,
  3065036388862362857053069856361207633773780728719872059, 398550711766798109086955841447698551154699878964647821345, 2490341791983227038974301560498768680350433445230940219, 399604315512666163324216202521772134107852198354222055455,
  3160818821779622329031823296765120148596144474987368518, 398071795218130614360613854995436511920946955745078214690, 2490341791983227017628769016598512885910309575134154760, 399412753570057927216921409143378345459899855963949105183,
  401418085903679229860980639541440904107607039305423327300, 2490341791983227017628437838090648661347055880256032801, 399604312589662888662410366114402468675286159042356969503, 3160818821779622329208361389957722139605410595645231170,
  2394559359067386565619021952998974957604315799826333730, 389237439962353320114059815723642179013193274855391258, 3735507572652208823695905100241729135252973076922302469, 395677237320454762023182757204604296927090779251121127464,
  394719408607266486605866927448501409239844005725337292832, 2490341791983227017628437837893518433516408451173126159, 399508533079860407939665887628890407067593007503153037343, 3160818821779622329218745745989095326249844182792147016,
  397784450842783524764081971672647139924178760156485976098, 1825870165588559546727135840880863951185881813608697864, 4118643150060188369397556847851211903877053527262560280, 2496294579943347048867136835771891918543840709192777775,
  399508534541362045270568805832575239783876027159085580319, 1251163876674005620530478015389566309967715260902019172, 397497029008048955907100927088003834927533325670784630802, 393186955451442237077725176831795784407010104739814314035,
  400843410214864639654691194463377056438926670069677363254, 393953239758257857256590557142778795068737509218387628074, 2490341791983227017628437837893518433516408450903969815, 399604315512666163324216202521772134107852198354222055455,
  393570133410994141666250176550337293041447032145087369283, 3927078284404074068174510350563953649944489787382759442, 396443502629063461000970558349512589369931312585522217002, 394432151831231298396261273428246757527480308732446969893,
  4405930526064282650903501427246318708665800575714590727, 394240586965619787627160318014659208785171344001661206533, 71
]

private theorem localCoverage199 :
    indexedCliqueCoverage localPlan199 localIndex199 17901563298311 34976324019199 localTags199 = true := by decide +kernel

theorem localCovered199 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901563298311 x) (upper : packedSubset x 34976324019199)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan199 localIndex199 localIndexSound199
    localCoverage199 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows199 kept (equal rfl ▸ correct) noClique

private def localKeys200 : List Nat := [17901563302423, 17901563302679]

private def localRows200 : List LiftReceipt := [liftRows102[19]'(by decide), liftRows102[20]'(by decide)]

private theorem alignedRows200 :
    localRows200.map (fun row => row.record.core) = localKeys200 := by rfl

private def localPlan200 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[34]'(by decide), batch0[61]'(by decide), batch3[2]'(by decide), batch3[28]'(by decide), batch3[30]'(by decide), batch3[54]'(by decide),
  batch4[22]'(by decide), batch4[23]'(by decide), batch4[24]'(by decide), batch4[34]'(by decide), batch5[4]'(by decide), batch5[11]'(by decide),
  batch5[36]'(by decide), batch6[57]'(by decide), batch7[46]'(by decide), batch8[19]'(by decide), batch8[21]'(by decide), batch9[16]'(by decide),
  batch9[18]'(by decide), batch9[43]'(by decide), batch16[18]'(by decide), batch16[28]'(by decide), batch17[43]'(by decide), batch18[10]'(by decide),
  batch19[58]'(by decide), batch27[34]'(by decide), batch27[58]'(by decide), batch30[36]'(by decide), batch30[39]'(by decide), batch30[41]'(by decide),
  batch33[41]'(by decide), batch33[62]'(by decide), batch36[61]'(by decide), batch37[1]'(by decide), batch39[20]'(by decide), batch42[50]'(by decide),
  batch42[55]'(by decide), batch42[56]'(by decide), batch43[13]'(by decide), batch43[16]'(by decide), batch43[17]'(by decide), batch43[22]'(by decide),
  batch43[30]'(by decide), batch43[37]'(by decide), batch43[38]'(by decide), batch89[8]'(by decide)
]
  ears := #[]
  accepted := localKeys200.contains
  exactCore := true

private def localIndex200 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17918743036439, 3, [0, 3, 7, 9], 21⟩, ⟨17901559239319, 2, [0, 3, 4, 5, 9], 27⟩, ⟨17901559501367, 2, [0, 3, 4, 5, 9], 26⟩, ⟨17901559501463, 3, [0, 3, 5, 9], 33⟩, ⟨17901559763479, 2, [0, 3, 4, 5, 9], 26⟩,
  ⟨17901563171415, 3, [0, 3, 8, 9], 36⟩, ⟨17901563171471, 3, [6, 8, 9], 37⟩, ⟨17901563171599, 3, [6, 8, 9], 32⟩, ⟨17901563175703, 2, [0, 3, 4, 8, 9], 28⟩, ⟨17901563298383, 3, [1, 8, 9], 35⟩, ⟨17901563302415, 3, [4, 5, 6, 9], 31⟩,
  ⟨17901563695639, 3, [0, 3, 5, 9], 31⟩, ⟨17901575754391, 3, [0, 8, 9], 28⟩, ⟨17901580075543, 2, [0, 3, 4, 8, 9], 25⟩, ⟨17901592658583, 3, [0, 3, 5, 9], 35⟩, ⟨17901592662551, 3, [0, 5, 8, 9], 28⟩, ⟨17901626212919, 3, [0, 8, 9], 26⟩,
  ⟨17901626213143, 3, [0, 8, 9], 26⟩, ⟨17901630407191, 3, [0, 3, 8, 9], 24⟩, ⟨17903710651159, 3, [0, 6, 7, 9], 33⟩, ⟨17903710781975, 3, [0, 5, 6, 9], 40⟩, ⟨17905853944599, 3, [0, 3, 7, 9], 29⟩, ⟨17905858265623, 3, [0, 3, 5, 9], 39⟩,
  ⟨17910149042711, 3, [0, 6, 7, 9], 28⟩, ⟨18451314790967, 3, [1, 4, 9], 21⟩, ⟨18451314922007, 2, [0, 1, 4, 6, 7], 18⟩, ⟨19001070731831, 3, [0, 3, 5, 7], 27⟩, ⟨19001070732055, 3, [0, 3, 5, 9], 33⟩, ⟨19001070735895, 3, [0, 5, 9], 19⟩,
  ⟨20100582359607, 3, [0, 4, 7, 8], 30⟩, ⟨20100586553879, 3, [4, 7, 8], 18⟩, ⟨22299609678615, 3, [0, 3, 9], 23⟩, ⟨22299609809431, 3, [0, 5, 7, 8], 17⟩, ⟨26697656320535, 3, [0, 3, 8], 17⟩, ⟨17901563171511, 3, [0, 3, 8, 9], 39⟩,
  ⟨17901563179575, 3, [0, 4, 8, 9], 34⟩, ⟨17901563179671, 3, [0, 3, 4], 33⟩, ⟨17901563298711, 3, [0, 3, 5, 9], 41⟩, ⟨17901563302455, 3, [0, 3, 8, 9], 17⟩, ⟨17901563302551, 3, [3, 4, 5, 9], 25⟩, ⟨17901563310615, 3, [0, 3, 4, 9], 31⟩,
  ⟨17901563433751, 3, [0, 5, 8, 9], 32⟩, ⟨17901563560503, 3, [0, 5, 8, 9], 24⟩, ⟨17901563564567, 3, [0, 5, 8, 9], 24⟩, ⟨17901563302711, 3, [0, 5, 6, 9], 32⟩
]

private theorem localIndexSound200 : checkSeedIndex localPlan200 localIndex200 = true :=
  index_of_summary_map localPlan200 (by decide +kernel)

private def localTags200 : Array Nat :=
  #[
  2394559359065967566777140790297240270102682377398976518, 395575480177543462451794596771235774271853163368360640538, 393474236980748458934174230897646503696711300695937978401, 1724076575254988673039673638353089671347515550984568851,
  396054376264987325478135031730255908119764552419259187219, 1825829241647124418772137176022318411770613551458881566, 393378488162190450771372338677439609506474554412955664408, 3065036388862362857052744223633632370134420816694345731,
  395006757367498999424161210018623261597032288739695656993, 396635001726855985043172611745216402640295704307494359066, 396150133851908427508428830437129189975580020461816778760, 392995367109590935708210248124940906594111455252737495055,
  393282663255450895280259055912266295946012122980530257927, 5630159836819203930868129398792
]

private theorem localCoverage200 :
    indexedCliqueCoverage localPlan200 localIndex200 17901563302407 34976324023295 localTags200 = true := by decide +kernel

theorem localCovered200 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901563302407 x) (upper : packedSubset x 34976324023295)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan200 localIndex200 localIndexSound200
    localCoverage200 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows200 kept (equal rfl ▸ correct) noClique

private def localKeys201 : List Nat := [17901563300375, 17901563300503, 17901563300631, 17901563562519, 17901563562775, 17901596854807, 17901596855063, 17901597116951, 17901597117207]

private def localRows201 : List LiftReceipt := [liftRows102[21]'(by decide), liftRows102[29]'(by decide), liftRows102[25]'(by decide), liftRows102[23]'(by decide), liftRows102[27]'(by decide), liftRows102[22]'(by decide), liftRows102[26]'(by decide), liftRows102[24]'(by decide), liftRows102[28]'(by decide)]

private theorem alignedRows201 :
    localRows201.map (fun row => row.record.core) = localKeys201 := by rfl

private def localPlan201 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[30]'(by decide), batch0[34]'(by decide), batch0[61]'(by decide), batch1[0]'(by decide), batch1[52]'(by decide), batch1[56]'(by decide),
  batch3[18]'(by decide), batch3[22]'(by decide), batch3[25]'(by decide), batch3[31]'(by decide), batch3[35]'(by decide), batch3[51]'(by decide),
  batch4[13]'(by decide), batch4[15]'(by decide), batch4[16]'(by decide), batch4[22]'(by decide), batch4[27]'(by decide), batch5[10]'(by decide),
  batch6[55]'(by decide), batch6[59]'(by decide), batch6[63]'(by decide), batch7[17]'(by decide), batch8[19]'(by decide), batch8[21]'(by decide),
  batch8[63]'(by decide), batch9[16]'(by decide), batch9[17]'(by decide), batch9[18]'(by decide), batch9[20]'(by decide), batch15[26]'(by decide),
  batch15[28]'(by decide), batch15[56]'(by decide), batch17[44]'(by decide), batch17[58]'(by decide), batch17[59]'(by decide), batch18[7]'(by decide),
  batch18[8]'(by decide), batch19[58]'(by decide), batch20[8]'(by decide), batch20[11]'(by decide), batch21[38]'(by decide), batch27[32]'(by decide),
  batch28[7]'(by decide), batch28[8]'(by decide), batch28[42]'(by decide), batch30[39]'(by decide), batch30[40]'(by decide), batch30[48]'(by decide),
  batch33[43]'(by decide), batch33[45]'(by decide), batch36[61]'(by decide), batch37[1]'(by decide), batch39[20]'(by decide), batch39[22]'(by decide),
  batch41[37]'(by decide), batch42[45]'(by decide), batch42[57]'(by decide), batch43[13]'(by decide), batch43[14]'(by decide), batch43[15]'(by decide),
  batch43[18]'(by decide), batch43[21]'(by decide), batch43[30]'(by decide), batch43[38]'(by decide), batch47[4]'(by decide), batch78[51]'(by decide),
  batch81[22]'(by decide), batch89[7]'(by decide), batch89[9]'(by decide), batch89[10]'(by decide), batch89[20]'(by decide), batch99[6]'(by decide),
  batch99[8]'(by decide)
]
  ears := #[]
  accepted := localKeys201.contains
  exactCore := true

private def localIndex201 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901592535575, 2, [0, 1, 3, 4, 6], 23⟩, ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17918743036439, 3, [0, 3, 7, 9], 21⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨17901558983223, 3, [0, 1, 4, 9], 35⟩, ⟨17901558983447, 3, [0, 1, 4, 9], 38⟩,
  ⟨17901559366295, 3, [3, 4, 5, 7], 29⟩, ⟨17901559499319, 2, [0, 3, 4, 5, 9], 26⟩, ⟨17901559499543, 3, [0, 3, 4, 5], 37⟩, ⟨17901559503383, 2, [0, 3, 4, 5, 9], 26⟩, ⟨17901559507479, 2, [3, 4, 5, 6, 7], 26⟩, ⟨17901559630359, 3, [0, 3, 5, 7], 33⟩,
  ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩, ⟨17901563169423, 3, [6, 8, 9], 43⟩, ⟨17901563169551, 2, [1, 6, 8, 9], 31⟩, ⟨17901563171415, 3, [0, 3, 8, 9], 36⟩, ⟨17901563173391, 3, [4, 6, 8, 9], 44⟩, ⟨17901563300367, 3, [6, 8, 9], 31⟩,
  ⟨17901575752471, 3, [0, 6, 8, 9], 30⟩, ⟨17901575756311, 3, [0, 3, 4, 6], 29⟩, ⟨17901575760407, 2, [0, 1, 3, 4, 6], 25⟩, ⟨17901575883287, 2, [0, 4, 6, 8, 9], 25⟩, ⟨17901592658583, 3, [0, 3, 5, 9], 35⟩, ⟨17901592662551, 3, [0, 5, 8, 9], 28⟩,
  ⟨17901626083895, 3, [0, 3, 4, 6], 25⟩, ⟨17901626212919, 3, [0, 8, 9], 26⟩, ⟨17901626213015, 2, [3, 4, 5, 6, 9], 23⟩, ⟨17901626213143, 3, [0, 8, 9], 26⟩, ⟨17901626214935, 3, [3, 4, 6, 9], 25⟩, ⟨17903706458775, 3, [0, 3, 4, 9], 27⟩,
  ⟨17903706458903, 3, [0, 4, 7, 9], 32⟩, ⟨17903706589719, 3, [0, 4, 7, 9], 36⟩, ⟨17905853946391, 3, [0, 3, 7, 9], 41⟩, ⟨17905854202647, 3, [0, 5, 7, 9], 37⟩, ⟨17905854204439, 3, [0, 4, 5, 7], 35⟩, ⟨17905858134807, 3, [0, 3, 5, 9], 41⟩,
  ⟨17905858136599, 3, [0, 3, 9], 23⟩, ⟨17910149042711, 3, [0, 6, 7, 9], 28⟩, ⟨17910153110039, 3, [0, 4, 6], 26⟩, ⟨17910153232919, 3, [0, 6, 7, 9], 32⟩, ⟨17918738973463, 3, [0, 5, 7, 9], 27⟩, ⟨18451314789015, 2, [0, 2, 3, 5, 6], 18⟩,
  ⟨18451318981399, 3, [0, 8, 9], 28⟩, ⟨18451318983191, 3, [3, 4, 8], 20⟩, ⟨18451348472343, 3, [5, 8, 9], 23⟩, ⟨19001070732055, 3, [0, 3, 5, 9], 33⟩, ⟨19001070733847, 3, [0, 3, 8], 19⟩, ⟨19001070993943, 3, [0, 5, 7], 21⟩,
  ⟨20100582359703, 3, [3, 7, 8], 23⟩, ⟨20100582361623, 3, [4, 7, 8], 18⟩, ⟨22299609678615, 3, [0, 3, 9], 23⟩, ⟨22299609809431, 3, [0, 5, 7, 8], 17⟩, ⟨26697656320535, 3, [0, 3, 8], 17⟩, ⟨26697656451607, 3, [0, 4, 5, 8], 20⟩,
  ⟨17901559106231, 3, [0, 4, 5, 9], 31⟩, ⟨17901563169495, 3, [0, 2, 3, 9], 33⟩, ⟨17901563181591, 3, [0, 3, 4, 6], 39⟩, ⟨17901563298711, 3, [0, 3, 5, 9], 41⟩, ⟨17901563300407, 3, [0, 3, 8, 9], 24⟩, ⟨17901563300439, 3, [3, 5, 8, 9], 33⟩,
  ⟨17901563304471, 3, [0, 3, 4, 9], 20⟩, ⟨17901563308567, 3, [0, 4, 9], 15⟩, ⟨17901563433751, 3, [0, 5, 8, 9], 32⟩, ⟨17901563564567, 3, [0, 5, 8, 9], 24⟩, ⟨17901592660535, 3, [0, 5, 8, 9], 32⟩, ⟨20100586686983, 3, [0, 6, 8], 19⟩,
  ⟨22299605879319, 3, [0, 4, 5, 7], 20⟩, ⟨17901563300663, 3, [0, 3, 8, 9], 32⟩, ⟨17901563304599, 3, [0, 3, 4, 9], 43⟩, ⟨17901563304727, 3, [0, 4, 5, 9], 28⟩, ⟨17901563570711, 3, [0, 4, 6, 7], 34⟩, ⟨20100616178183, 3, [3, 8, 9], 23⟩,
  ⟨20100619977239, 3, [0, 3, 6, 8], 30⟩
]

private theorem localIndexSound201 : checkSeedIndex localPlan201 localIndex201 = true :=
  index_of_summary_map localPlan201 (by decide +kernel)

private def localTags201 : Array Nat :=
  #[
  2298771080231360411963252728277938890506173618462261260, 4501768496800599000376152045404177440928872420400037913, 2969248201439907832068641442513548775170850596347646004, 397018186995362850699860609569875579364078000498528026656,
  2394559359067359002684993160836373270338085725726773294, 397299537661017587417447737176779872103424244880817192986, 3065036388863748508155166007578572087554961036784242739, 396826645514091143155993611802353122868215187812026286113,
  2394559359065967588034729920240517788609062647648948268, 397305544432747017428441554321442336026635030763568824346, 393282683806793237951713683058111696966113997052217200691, 392995342355809767453390770090887884257028170653134295110,
  392707978979915572227269949212911686567938015176846475283, 2969248110027757063383897408405693854028420031537418257, 397018185533861213368957691366190746647794980842595483680, 3256601254607680139049469024939452968466383418428100653,
  392612249161703981362502784180483063492965186386537218087, 3065036388862362857052744228573378920336373385246478375, 396635083571126095125522328453694762727900471637657649185, 3735507572652208823695905105164550742424813269837942826,
  396060307130021463965484794393631582692654168972401901608, 4405930526062884770587117675105353558383778375640420385, 3735507572652208823695905100241729135252973076922302469, 396060305668497526229546289739224330274461629935528771624,
  383128361356558400434102216928174360185509483638493220, 383128361334259356335543704995375483291629467479900206, 670475569723401171561499409022581006587259419541307438, 2969248110027757063383897408405693854028420031537414152,
  393186901374500399706729572180571432463253520943044165664, 397688592410688370236766308453765828041458828356173168659, 394144716933592732078199241308811654323886684280064180237, 394527808665906987824398178323554796796384870540476878855,
  398927773250584220565832942692617334476986283562595979283, 9775664476108152811816523788713276532190939990563098632, 393474238351573867365680113282290784401416849123856351239, 8086238919556517166077251354632
]

private theorem localCoverage201 :
    indexedCliqueCoverage localPlan201 localIndex201 17901563300359 34976324025343 localTags201 = true := by decide +kernel

theorem localCovered201 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901563300359 x) (upper : packedSubset x 34976324025343)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan201 localIndex201 localIndexSound201
    localCoverage201 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows201 kept (equal rfl ▸ correct) noClique

private def localKeys202 : List Nat := []

private def localRows202 : List LiftReceipt := []

private theorem alignedRows202 :
    localRows202.map (fun row => row.record.core) = localKeys202 := by rfl

private def localPlan202 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch4[11]'(by decide), batch4[13]'(by decide), batch4[15]'(by decide), batch4[16]'(by decide), batch4[17]'(by decide), batch4[22]'(by decide),
  batch4[23]'(by decide), batch4[25]'(by decide), batch4[26]'(by decide), batch5[4]'(by decide), batch5[6]'(by decide), batch5[7]'(by decide),
  batch5[8]'(by decide), batch5[9]'(by decide)
]
  ears := #[]
  accepted := localKeys202.contains
  exactCore := true

private def localIndex202 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901563168535, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩, ⟨17901563169423, 3, [6, 8, 9], 43⟩, ⟨17901563169551, 2, [1, 6, 8, 9], 31⟩, ⟨17901563170319, 3, [4, 6, 8, 9], 38⟩, ⟨17901563171415, 3, [0, 3, 8, 9], 36⟩,
  ⟨17901563171471, 3, [6, 8, 9], 37⟩, ⟨17901563172367, 3, [4, 6, 8, 9], 36⟩, ⟨17901563172375, 3, [3, 4, 6, 8], 35⟩, ⟨17901563298383, 3, [1, 8, 9], 35⟩, ⟨17901563298447, 3, [5, 8, 9], 33⟩, ⟨17901563298575, 3, [1, 5, 8, 9], 39⟩,
  ⟨17901563299343, 3, [4, 8, 9], 32⟩, ⟨17901563299351, 2, [3, 4, 6, 8, 9], 30⟩
]

private theorem localIndexSound202 : checkSeedIndex localPlan202 localIndex202 = true :=
  index_of_summary_map localPlan202 (by decide +kernel)

private def localTags202 : Array Nat :=
  #[
  383128361334243703346665341826056168059669983619973131, 4405930526064279247721241196771975679404312421929582638, 4405930526064278907438874275833512216029687380796116992, 766258001078234398053540217709953003794477977172512768,
  287354697426804154550436583145697350835643639625154563, 287354606082953884092011325696186875134655462965641220, 9679873272887626494341270415805728990042904428557500420, 4405930526064277206027039671141194899156650221686358028,
  392318925690832068984190657650214094614001774718896771072, 392318925690832068984185465353355559786373244222299377666, 373668646913
]

private theorem localCoverage202 :
    indexedCliqueCoverage localPlan202 localIndex202 17901563299335 34976324026367 localTags202 = true := by decide +kernel

theorem localCovered202 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901563299335 x) (upper : packedSubset x 34976324026367)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan202 localIndex202 localIndexSound202
    localCoverage202 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows202 kept (equal rfl ▸ correct) noClique

private def localKeys203 : List Nat := [17901563232791, 17901563232823, 17901563233047, 17901563240983, 17901563494935, 17901563503127, 17901563757079, 17901580010007, 17905858200087, 19001074860567, 19001074860823, 19001075384855, 20100586488343, 22299609743895, 26697656254999]

private def localRows203 : List LiftReceipt := [liftRows102[30]'(by decide), liftRows103[10]'(by decide), liftRows103[11]'(by decide), liftRows103[8]'(by decide), liftRows103[7]'(by decide), liftRows103[9]'(by decide), liftRows103[5]'(by decide), liftRows103[4]'(by decide), liftRows103[3]'(by decide), liftRows103[2]'(by decide), liftRows103[12]'(by decide), liftRows103[6]'(by decide), liftRows103[1]'(by decide), liftRows103[0]'(by decide), liftRows102[31]'(by decide)]

private theorem alignedRows203 :
    localRows203.map (fun row => row.record.core) = localKeys203 := by rfl

private def localPlan203 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[22]'(by decide), batch0[30]'(by decide), batch0[34]'(by decide), batch0[51]'(by decide), batch0[54]'(by decide), batch0[61]'(by decide),
  batch1[24]'(by decide), batch1[32]'(by decide), batch2[34]'(by decide), batch4[55]'(by decide), batch4[56]'(by decide), batch4[60]'(by decide),
  batch5[1]'(by decide), batch5[24]'(by decide), batch5[40]'(by decide), batch7[7]'(by decide), batch8[8]'(by decide), batch8[26]'(by decide),
  batch8[43]'(by decide), batch9[7]'(by decide), batch9[13]'(by decide), batch9[28]'(by decide), batch9[41]'(by decide), batch9[59]'(by decide),
  batch15[39]'(by decide), batch15[44]'(by decide), batch15[51]'(by decide), batch15[63]'(by decide), batch16[9]'(by decide), batch16[26]'(by decide),
  batch18[2]'(by decide), batch18[7]'(by decide), batch18[11]'(by decide), batch18[12]'(by decide), batch18[33]'(by decide), batch18[52]'(by decide),
  batch19[45]'(by decide), batch19[53]'(by decide), batch20[2]'(by decide), batch20[10]'(by decide), batch27[43]'(by decide), batch27[47]'(by decide),
  batch27[53]'(by decide), batch28[1]'(by decide), batch28[3]'(by decide), batch28[12]'(by decide), batch30[28]'(by decide), batch31[15]'(by decide),
  batch31[32]'(by decide), batch32[32]'(by decide), batch33[34]'(by decide), batch33[53]'(by decide), batch33[54]'(by decide), batch33[56]'(by decide),
  batch33[59]'(by decide), batch34[19]'(by decide), batch34[31]'(by decide), batch35[20]'(by decide), batch36[61]'(by decide), batch36[63]'(by decide),
  batch37[2]'(by decide), batch37[12]'(by decide), batch37[50]'(by decide), batch39[1]'(by decide), batch39[2]'(by decide), batch39[10]'(by decide),
  batch40[41]'(by decide), batch40[51]'(by decide), batch40[61]'(by decide), batch43[0]'(by decide), batch43[5]'(by decide), batch43[34]'(by decide),
  batch43[35]'(by decide), batch43[42]'(by decide), batch43[43]'(by decide), batch43[44]'(by decide), batch43[52]'(by decide), batch46[25]'(by decide),
  batch46[27]'(by decide), batch46[34]'(by decide), batch47[48]'(by decide), batch58[49]'(by decide), batch75[22]'(by decide), batch75[41]'(by decide),
  batch78[40]'(by decide), batch78[50]'(by decide), batch80[39]'(by decide), batch81[20]'(by decide), batch81[34]'(by decide), batch81[38]'(by decide),
  batch84[39]'(by decide), batch84[58]'(by decide), batch85[45]'(by decide), batch85[47]'(by decide), batch86[1]'(by decide), batch96[49]'(by decide)
]
  ears := #[]
  accepted := localKeys203.contains
  exactCore := true

private def localIndex203 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901563232783, 3, [1, 5, 9], 25⟩, ⟨17901592535575, 2, [0, 1, 3, 4, 6], 23⟩, ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17905853948439, 3, [0, 1, 4, 7], 22⟩, ⟨17910149431831, 3, [5, 6, 7, 9], 25⟩, ⟨17918743036439, 3, [0, 3, 7, 9], 21⟩,
  ⟨22299672592919, 2, [0, 2, 6, 7, 8], 14⟩, ⟨26701946962455, 3, [0, 5, 8], 15⟩, ⟨17901559046935, 3, [0, 3, 4, 9], 33⟩, ⟨17901563232799, 2, [1, 2, 5, 9], 30⟩, ⟨17901563232815, 2, [1, 5, 6, 9], 29⟩, ⟨17901563233039, 3, [5, 8, 9], 43⟩,
  ⟨17901563240975, 2, [1, 4, 8, 9], 28⟩, ⟨17901563494927, 2, [1, 5, 8, 9], 27⟩, ⟨17901563757071, 3, [1, 8, 9], 43⟩, ⟨17901575815959, 3, [0, 5, 8, 9], 34⟩, ⟨17901592592951, 3, [0, 3, 9], 27⟩, ⟨17901592855063, 3, [3, 5, 6, 7], 27⟩,
  ⟨17901596787223, 3, [0, 3, 5, 6], 28⟩, ⟨17901626147383, 2, [0, 4, 5, 6, 9], 23⟩, ⟨17901626155543, 2, [3, 4, 6, 7, 8], 23⟩, ⟨17901626671639, 2, [3, 5, 6, 7, 8], 23⟩, ⟨17901630341655, 3, [3, 4, 6], 15⟩, ⟨17901642924567, 3, [4, 5, 6], 25⟩,
  ⟨17903706522167, 3, [0, 5, 7, 9], 31⟩, ⟨17903706522391, 3, [0, 5, 7, 9], 41⟩, ⟨17903706530327, 2, [0, 4, 5, 7, 9], 22⟩, ⟨17903706784279, 3, [4, 5, 7, 9], 23⟩, ⟨17903707046423, 3, [0, 5, 7, 9], 25⟩, ⟨17903710716439, 3, [0, 5, 7, 9], 33⟩,
  ⟨17905854464791, 3, [0, 3, 5, 9], 27⟩, ⟨17905858134807, 3, [0, 3, 5, 9], 41⟩, ⟨17905858396695, 2, [3, 5, 7, 8, 9], 21⟩, ⟨17905858658839, 3, [0, 3, 5], 17⟩, ⟨17905874911767, 3, [5, 6, 9], 24⟩, ⟨17905921114647, 2, [0, 3, 5, 6, 9], 21⟩,
  ⟨17910148973111, 3, [0, 7, 9], 21⟩, ⟨17910148981271, 3, [0, 4, 7], 23⟩, ⟨17910149235223, 3, [3, 4, 7, 9], 33⟩, ⟨17910153167383, 3, [0, 3, 6, 9], 21⟩, ⟨18451314852407, 3, [0, 5, 8, 9], 19⟩, ⟨18451314852631, 3, [5, 7, 8], 25⟩,
  ⟨18451314860567, 3, [0, 4, 7, 8], 30⟩, ⟨18451315114519, 3, [5, 7, 8], 19⟩, ⟨18451315376663, 3, [0, 5, 7, 8], 30⟩, ⟨18451319046679, 2, [0, 2, 6, 7, 8], 18⟩, ⟨19001070666295, 3, [0, 5, 7], 25⟩, ⟨19001087443479, 2, [0, 2, 5, 6, 8], 17⟩,
  ⟨19001137775127, 3, [3, 7, 8], 18⟩, ⟨19005369762327, 3, [0, 3, 5], 23⟩, ⟨20100582294071, 2, [0, 3, 4, 7, 8], 16⟩, ⟨20100582498839, 3, [0, 4, 8], 21⟩, ⟨20100582556183, 2, [0, 3, 4, 7, 8], 16⟩, ⟨20100582752791, 3, [0, 5, 7], 17⟩,
  ⟨20100586423063, 3, [0, 3, 8], 17⟩, ⟨20100599071255, 2, [0, 2, 3, 4, 8], 16⟩, ⟨20100649402903, 2, [0, 3, 4, 6, 8], 16⟩, ⟨20104877261335, 2, [0, 2, 3, 6, 7], 16⟩, ⟨22299609678615, 3, [0, 3, 9], 23⟩, ⟨22299609686551, 3, [0, 7, 8], 16⟩,
  ⟨22299610202647, 3, [0, 5, 7, 8], 27⟩, ⟨22299622326807, 3, [4, 5, 8], 18⟩, ⟨22303900516887, 3, [0, 3, 5, 7], 33⟩, ⟨26697652060727, 3, [0, 7, 8], 17⟩, ⟨26697652060951, 3, [0, 8, 9], 19⟩, ⟨26697652322839, 3, [4, 5, 7, 8], 16⟩,
  ⟨27797163688471, 3, [0, 3, 8], 15⟩, ⟨28896679445015, 3, [0, 3, 8], 15⟩, ⟨31095702700567, 3, [0, 3, 8], 17⟩, ⟨17901563233079, 3, [0, 3, 8, 9], 39⟩, ⟨17901563241015, 2, [0, 4, 5, 6, 9], 29⟩, ⟨17901563494967, 3, [0, 5, 8, 9], 35⟩,
  ⟨17901563495191, 3, [0, 5, 6, 7], 31⟩, ⟨17901563757111, 3, [0, 5, 6, 9], 41⟩, ⟨17901563757335, 3, [0, 3, 5], 17⟩, ⟨17901563765271, 3, [3, 5, 7, 8], 28⟩, ⟨17901564019223, 3, [3, 5, 7, 8], 27⟩, ⟨17901580010023, 2, [0, 5, 6, 8, 9], 26⟩,
  ⟨17901580018199, 3, [4, 6, 7, 8], 28⟩, ⟨17901580534295, 3, [3, 5, 7, 8], 28⟩, ⟨17901626147607, 3, [0, 5, 6], 30⟩, ⟨17905858134583, 3, [0, 3, 8, 9], 39⟩, ⟨19001070674455, 2, [0, 3, 4, 8], 18⟩, ⟨19001075122711, 3, [0, 5, 7, 8], 31⟩,
  ⟨20100582294295, 3, [0, 3, 9], 23⟩, ⟨20100586496535, 3, [3, 4, 8], 17⟩, ⟨21200098116119, 3, [3, 7, 8], 23⟩, ⟨22299605819927, 3, [4, 5, 7, 8], 22⟩, ⟨22299609743911, 3, [0, 5, 8, 9], 17⟩, ⟨22299610006039, 3, [0, 5, 7, 8], 23⟩,
  ⟨23399121371671, 3, [0, 3, 7, 8], 20⟩, ⟨24498632999447, 3, [2, 3, 8], 22⟩, ⟨26697656263191, 3, [3, 4, 8], 17⟩, ⟨26697656779287, 3, [3, 5, 7, 8], 17⟩, ⟨26697668837911, 3, [0, 5, 6, 8], 17⟩, ⟨19001075385111, 3, [0, 3, 5], 23⟩
]

private theorem localIndexSound203 : checkSeedIndex localPlan203 localIndex203 = true :=
  index_of_summary_map localPlan203 (by decide +kernel)

private def localTags203 : Array Nat :=
  #[
  2969248110027757063383897408405693854028420031537414152, 4501768496912104768078583815011191448084844346070859808, 400945228649900893442638901323954488063874406286422052932, 4501768496800599000376152045404177442083781730630438998,
  3256601254607680160332694798781438627964828988148158471, 395677235858038808090935207560827091240152981596499607591, 4022860717232131899340382847367440085295850725934501917, 394527849588019737706977182162712568562838405295022997547,
  4022860717232131899340382847367440085295850725666459666, 400562096088044285216080306452127204045752343640971083819, 396539279215951878528421829350861165752034782229739933740, 3065036388862362857052744228659212653527323198198386693,
  400274741482031029348798930269993839763818904237440630817, 2298771080232775647599711867574879654797017040604696619, 4501768496800599000376152045404177440928872420400037913, 399795762087388170535841706441591770352318958798901022812,
  3927078284404074068174510350563953649944489787382763595, 394815196886503894526815361314087237027308766559197659178, 3065036388862362857052744223633632371307063299564179458, 396730842620753085276276151897320621699112667480483561505,
  389212593966216657279403912879090280118144129235750952, 383128361267340467995407785526783256765033287431028741, 3256601254607680139049144342970379946981235082668605486, 4118643150061586951292230373222321083965387360111689767,
  393761585742094612153180179422878563935297149759333072943, 400370554513955478275924004866392483009602427496397602840, 398933743577322204376631003122901910184779552938493808735, 4107
]

private theorem localCoverage203 :
    indexedCliqueCoverage localPlan203 localIndex203 17901563232775 34976323953471 localTags203 = true := by decide +kernel

theorem localCovered203 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901563232775 x) (upper : packedSubset x 34976323953471)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan203 localIndex203 localIndexSound203
    localCoverage203 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows203 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8

namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys204 : List Nat := [17901563232919, 17901563241111, 17901563757207, 17905858200215, 19001074860695, 19001075384983]

private def localRows204 : List LiftReceipt := [liftRows103[13]'(by decide), liftRows103[18]'(by decide), liftRows103[16]'(by decide), liftRows103[15]'(by decide), liftRows103[14]'(by decide), liftRows103[17]'(by decide)]

private theorem alignedRows204 :
    localRows204.map (fun row => row.record.core) = localKeys204 := by rfl

private def localPlan204 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[30]'(by decide), batch0[54]'(by decide), batch0[61]'(by decide), batch1[50]'(by decide), batch2[2]'(by decide), batch2[60]'(by decide),
  batch3[6]'(by decide), batch3[33]'(by decide), batch4[59]'(by decide), batch5[16]'(by decide), batch6[50]'(by decide), batch6[60]'(by decide),
  batch7[25]'(by decide), batch8[43]'(by decide), batch9[8]'(by decide), batch15[22]'(by decide), batch15[42]'(by decide), batch18[2]'(by decide),
  batch18[7]'(by decide), batch18[12]'(by decide), batch19[53]'(by decide), batch20[10]'(by decide), batch21[16]'(by decide), batch27[30]'(by decide),
  batch27[45]'(by decide), batch32[32]'(by decide), batch35[17]'(by decide), batch36[61]'(by decide), batch37[2]'(by decide), batch37[50]'(by decide),
  batch38[41]'(by decide), batch43[1]'(by decide), batch46[26]'(by decide), batch60[13]'(by decide), batch75[21]'(by decide), batch78[40]'(by decide),
  batch78[42]'(by decide), batch78[48]'(by decide), batch80[35]'(by decide), batch81[2]'(by decide), batch81[35]'(by decide), batch84[38]'(by decide),
  batch85[22]'(by decide), batch85[34]'(by decide), batch85[42]'(by decide), batch87[57]'(by decide), batch93[53]'(by decide), batch96[49]'(by decide),
  batch96[61]'(by decide), batch98[0]'(by decide), batch98[10]'(by decide), batch98[44]'(by decide)
]
  ears := #[]
  accepted := localKeys204.contains
  exactCore := true

private def localIndex204 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901592535575, 2, [0, 1, 3, 4, 6], 23⟩, ⟨17910149431831, 3, [5, 6, 7, 9], 25⟩, ⟨17918743036439, 3, [0, 3, 7, 9], 21⟩, ⟨17901558981527, 2, [0, 3, 4, 5, 6], 28⟩, ⟨17901559038647, 3, [0, 3, 5, 9], 35⟩, ⟨17901559235479, 3, [0, 3, 5, 9], 35⟩,
  ⟨17901559243415, 2, [3, 4, 5, 6, 7], 27⟩, ⟨17901559505559, 2, [3, 4, 5, 6, 7], 26⟩, ⟨17901563232911, 3, [5, 8, 9], 43⟩, ⟨17901563429527, 3, [3, 5, 7, 8], 35⟩, ⟨17901575750551, 3, [0, 3, 8, 9], 35⟩, ⟨17901575758471, 2, [0, 1, 3, 4, 6], 25⟩,
  ⟨17901576274583, 2, [0, 1, 3, 5, 6], 25⟩, ⟨17901596787223, 3, [0, 3, 5, 6], 28⟩, ⟨17901626147479, 2, [0, 3, 4, 5, 6], 23⟩, ⟨17903706456983, 3, [0, 3, 7, 9], 35⟩, ⟨17903706522263, 2, [0, 3, 5, 7, 9], 22⟩, ⟨17905854464791, 3, [0, 3, 5, 9], 27⟩,
  ⟨17905858134807, 3, [0, 3, 5, 9], 41⟩, ⟨17905858658839, 3, [0, 3, 5], 17⟩, ⟨17910148981271, 3, [0, 4, 7], 23⟩, ⟨17910153167383, 3, [0, 3, 6, 9], 21⟩, ⟨17914443940375, 3, [0, 3, 7, 9], 29⟩, ⟨18451314787223, 3, [1, 3, 8], 21⟩,
  ⟨18451314852503, 2, [0, 2, 3, 4, 5], 18⟩, ⟨19005369762327, 3, [0, 3, 5], 23⟩, ⟨20104877195927, 3, [0, 6, 7], 23⟩, ⟨22299609678615, 3, [0, 3, 9], 23⟩, ⟨22299610202647, 3, [0, 5, 7, 8], 27⟩, ⟨22303900516887, 3, [0, 3, 5, 7], 33⟩,
  ⟨24498628739735, 3, [0, 2, 7, 8], 21⟩, ⟨17901563233175, 3, [0, 3, 5], 17⟩, ⟨17901580010119, 3, [3, 5, 6, 8], 31⟩, ⟨17910153102231, 3, [0, 3, 9], 23⟩, ⟨19001070674567, 3, [0, 3, 7, 8], 30⟩, ⟨20100582294295, 3, [0, 3, 9], 23⟩,
  ⟨20100582302359, 2, [0, 3, 4, 5, 6], 17⟩, ⟨20100586488471, 3, [0, 3, 8], 15⟩, ⟨21200093921943, 3, [2, 3, 8], 19⟩, ⟨22299605557911, 3, [3, 4, 7, 8], 21⟩, ⟨22299609744023, 3, [0, 3, 7], 16⟩, ⟨23399121306263, 3, [0, 3, 5, 8], 29⟩,
  ⟨26697652069015, 2, [3, 4, 6, 7, 8], 15⟩, ⟨26697652585111, 3, [3, 5, 7, 8], 17⟩, ⟨26697656255127, 3, [0, 3, 8], 15⟩, ⟨27797167817367, 3, [0, 3, 8], 24⟩, ⟨17905858208263, 2, [3, 5, 6, 7, 9], 23⟩, ⟨19001075385111, 3, [0, 3, 5], 23⟩,
  ⟨20100586947095, 2, [0, 2, 5, 6, 7], 18⟩, ⟨26701946962455, 3, [0, 2, 5, 8], 22⟩, ⟨28896679510551, 3, [2, 3, 8], 19⟩, ⟨17918743560727, 3, [0, 3, 5, 7], 33⟩
]

private theorem localIndexSound204 : checkSeedIndex localPlan204 localIndex204 = true :=
  index_of_summary_map localPlan204 (by decide +kernel)

private def localTags204 : Array Nat :=
  #[
  2969248110027757063383897408405693854028420031537414152, 4028845657870059983071648569352722464553183746264727584, 394623643712994698975784862426226432877833382948220764203, 395102564554821857544798093815288286676198542849166610434,
  2490341791984625259116127025052823666539253222004559898, 395006774814507915505733187903982396054524253718167158815, 3166759916633896288015461095868924964308116954765922352, 392420700372142149590769249244009910439544307787692965922,
  3065036388862362857052744223633707855366079716344598544, 395581450502988002339208830901727248857209812174864777249, 393091098480292601875129828030488505408900221219759067160, 3065036388862362857052744223633632370134420816694345731,
  395677218320597584656535980717197628326032238660334780449, 2969248110027757084605138796603425053675014019818328087, 394527875895071506325174512358044201614748887551412600864, 5998094154056178267806462265812599932352997017849907
]

private theorem localCoverage204 :
    indexedCliqueCoverage localPlan204 localIndex204 17901563232903 34976323953599 localTags204 = true := by decide +kernel

theorem localCovered204 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901563232903 x) (upper : packedSubset x 34976323953599)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan204 localIndex204 localIndexSound204
    localCoverage204 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows204 kept (equal rfl ▸ correct) noClique

private def localKeys205 : List Nat := []

private def localRows205 : List LiftReceipt := []

private theorem alignedRows205 :
    localRows205.map (fun row => row.record.core) = localKeys205 := by rfl

private def localPlan205 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch2[3]'(by decide), batch2[7]'(by decide), batch4[57]'(by decide), batch4[58]'(by decide)
]
  ears := #[]
  accepted := localKeys205.contains
  exactCore := true

private def localIndex205 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901559038671, 3, [1, 2, 5, 9], 33⟩, ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901563232847, 3, [1, 8, 9], 43⟩, ⟨17901563232855, 3, [0, 3, 5], 31⟩
]

private theorem localIndexSound205 : checkSeedIndex localPlan205 localIndex205 = true :=
  index_of_summary_map localPlan205 (by decide +kernel)

private def localTags205 : Array Nat :=
  #[
  392516408177509764196565290746438050881214110503900020743, 5630151374283126396242777800712
]

private theorem localCoverage205 :
    indexedCliqueCoverage localPlan205 localIndex205 17901563232839 34976323953663 localTags205 = true := by decide +kernel

theorem localCovered205 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901563232839 x) (upper : packedSubset x 34976323953663)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan205 localIndex205 localIndexSound205
    localCoverage205 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows205 kept (equal rfl ▸ correct) noClique

private def localKeys206 : List Nat := [17901563236887, 17901563237015, 17901563237143]

private def localRows206 : List LiftReceipt := [liftRows103[19]'(by decide), liftRows103[21]'(by decide), liftRows103[20]'(by decide)]

private theorem alignedRows206 :
    localRows206.map (fun row => row.record.core) = localKeys206 := by rfl

private def localPlan206 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[61]'(by decide), batch1[50]'(by decide), batch2[2]'(by decide), batch2[3]'(by decide), batch2[7]'(by decide), batch2[26]'(by decide),
  batch2[34]'(by decide), batch2[60]'(by decide), batch3[2]'(by decide), batch3[30]'(by decide), batch4[23]'(by decide), batch4[24]'(by decide),
  batch4[57]'(by decide), batch5[0]'(by decide), batch5[36]'(by decide), batch6[50]'(by decide), batch6[57]'(by decide), batch7[7]'(by decide),
  batch7[11]'(by decide), batch8[16]'(by decide), batch9[8]'(by decide), batch9[12]'(by decide), batch15[22]'(by decide), batch15[42]'(by decide),
  batch15[44]'(by decide), batch15[49]'(by decide), batch17[42]'(by decide), batch17[43]'(by decide), batch17[53]'(by decide), batch20[10]'(by decide),
  batch27[30]'(by decide), batch27[45]'(by decide), batch27[47]'(by decide), batch27[51]'(by decide), batch30[33]'(by decide), batch33[37]'(by decide),
  batch36[61]'(by decide), batch39[2]'(by decide), batch42[56]'(by decide), batch43[0]'(by decide), batch43[1]'(by decide), batch43[4]'(by decide),
  batch43[6]'(by decide), batch43[30]'(by decide), batch43[36]'(by decide), batch47[48]'(by decide), batch60[13]'(by decide), batch60[14]'(by decide),
  batch62[6]'(by decide), batch75[36]'(by decide), batch81[33]'(by decide), batch81[37]'(by decide), batch85[44]'(by decide), batch93[60]'(by decide),
  batch97[53]'(by decide)
]
  ears := #[]
  accepted := localKeys206.contains
  exactCore := true

private def localIndex206 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17918743036439, 3, [0, 3, 7, 9], 21⟩, ⟨17901558981527, 2, [0, 3, 4, 5, 6], 28⟩, ⟨17901559038647, 3, [0, 3, 5, 9], 35⟩, ⟨17901559038671, 3, [1, 2, 5, 9], 33⟩, ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559042647, 3, [0, 2, 3, 9], 39⟩,
  ⟨17901559046935, 3, [0, 3, 4, 9], 33⟩, ⟨17901559235479, 3, [0, 3, 5, 9], 35⟩, ⟨17901559239319, 2, [0, 3, 4, 5, 9], 27⟩, ⟨17901559501463, 3, [0, 3, 5, 9], 33⟩, ⟨17901563171471, 3, [6, 8, 9], 37⟩, ⟨17901563171599, 3, [6, 8, 9], 32⟩,
  ⟨17901563232847, 3, [1, 8, 9], 43⟩, ⟨17901563236879, 2, [4, 5, 6, 9], 31⟩, ⟨17901563695639, 3, [0, 3, 5, 9], 31⟩, ⟨17901575750551, 3, [0, 3, 8, 9], 35⟩, ⟨17901575754391, 3, [0, 8, 9], 28⟩, ⟨17901575815959, 3, [0, 5, 8, 9], 34⟩,
  ⟨17901575819799, 3, [0, 4, 8, 9], 34⟩, ⟨17901592597015, 3, [0, 3, 6, 9], 32⟩, ⟨17901626147479, 2, [0, 3, 4, 5, 6], 23⟩, ⟨17901626151447, 3, [0, 3, 4, 9], 24⟩, ⟨17903706456983, 3, [0, 3, 7, 9], 35⟩, ⟨17903706522263, 2, [0, 3, 5, 7, 9], 22⟩,
  ⟨17903706522391, 3, [0, 5, 7, 9], 41⟩, ⟨17903706526231, 3, [0, 7, 9], 23⟩, ⟨17905853944471, 3, [0, 3, 7, 9], 31⟩, ⟨17905853944599, 3, [0, 3, 7, 9], 29⟩, ⟨17905854009879, 3, [0, 3, 7, 9], 39⟩, ⟨17910153167383, 3, [0, 3, 6, 9], 21⟩,
  ⟨18451314787223, 3, [1, 3, 8], 21⟩, ⟨18451314852503, 2, [0, 2, 3, 4, 5], 18⟩, ⟨18451314852631, 3, [5, 7, 8], 25⟩, ⟨18451314856471, 3, [0, 4, 9], 19⟩, ⟨19001070670359, 3, [0, 3, 8], 19⟩, ⟨20100582298135, 2, [0, 3, 4, 8, 9], 16⟩,
  ⟨22299609678615, 3, [0, 3, 9], 23⟩, ⟨26697652060951, 3, [0, 8, 9], 19⟩, ⟨17901563179671, 3, [0, 3, 4], 33⟩, ⟨17901563233079, 3, [0, 3, 8, 9], 39⟩, ⟨17901563233175, 3, [0, 3, 5], 17⟩, ⟨17901563236919, 3, [0, 3, 8, 9], 35⟩,
  ⟨17901563245079, 3, [0, 3, 4], 37⟩, ⟨17901563433751, 3, [0, 5, 8, 9], 32⟩, ⟨17901563499031, 3, [0, 3, 8, 9], 35⟩, ⟨17901626147607, 3, [0, 5, 6], 30⟩, ⟨17910153102231, 3, [0, 3, 9], 23⟩, ⟨17910153106071, 3, [0, 3, 6, 9], 29⟩,
  ⟨17918738846615, 3, [0, 5, 6, 7], 25⟩, ⟨19001074799255, 3, [0, 3, 8, 9], 25⟩, ⟨22299609682583, 3, [0, 3, 8], 19⟩, ⟨22299609747991, 3, [0, 3, 8, 9], 17⟩, ⟨26697656259095, 3, [0, 3, 9], 15⟩, ⟨17910153167383, 3, [0, 3, 6, 7], 28⟩,
  ⟨26697656259095, 3, [0, 3, 8], 24⟩
]

private theorem localIndexSound206 : checkSeedIndex localPlan206 localIndex206 = true :=
  index_of_summary_map localPlan206 (by decide +kernel)

private def localTags206 : Array Nat :=
  #[
  2394559359065967566777140790297240270102682377398976518, 397299537661017587417447737176779872103424244880817192986, 393665804769430147281261792385662153783851991029508149299, 2298771080231360411963252728277938891660520236438392876,
  4501768496800599000376152045404177440928872420400037913, 393953149145423959169126184195819062790668972388478357541, 1724076483106929646393377957452295071651399879847776270, 4022860717232131899340382847367440085295850725666455571,
  394240497904919156321262210661885645511591099494850035755, 1245159935487556992208526532613429008177270761995636755, 3927078284404074068174510350563953649944489787382759442, 394144712549020916148421078531726906803186398053693653034,
  392797830547352659231190821955776802070638100349540962319, 392612194994820431573824036207200547844670431162420891660, 71
]

private theorem localCoverage206 :
    indexedCliqueCoverage localPlan206 localIndex206 17901563236871 34976323957759 localTags206 = true := by decide +kernel

theorem localCovered206 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901563236871 x) (upper : packedSubset x 34976323957759)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan206 localIndex206 localIndexSound206
    localCoverage206 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows206 kept (equal rfl ▸ correct) noClique

private def localKeys207 : List Nat := [17901563234839, 17901563235095, 17901563238935, 17901563243031, 17901563496983, 19001074862615]

private def localRows207 : List LiftReceipt := [liftRows103[22]'(by decide), liftRows103[26]'(by decide), liftRows103[27]'(by decide), liftRows103[25]'(by decide), liftRows103[24]'(by decide), liftRows103[23]'(by decide)]

private theorem alignedRows207 :
    localRows207.map (fun row => row.record.core) = localKeys207 := by rfl

private def localPlan207 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[30]'(by decide), batch0[34]'(by decide), batch0[61]'(by decide), batch1[52]'(by decide), batch1[56]'(by decide), batch2[2]'(by decide),
  batch2[3]'(by decide), batch2[7]'(by decide), batch2[18]'(by decide), batch2[19]'(by decide), batch2[20]'(by decide), batch2[21]'(by decide),
  batch3[25]'(by decide), batch3[31]'(by decide), batch3[35]'(by decide), batch4[13]'(by decide), batch4[27]'(by decide), batch4[63]'(by decide),
  batch5[16]'(by decide), batch5[34]'(by decide), batch6[55]'(by decide), batch6[59]'(by decide), batch6[63]'(by decide), batch7[22]'(by decide),
  batch7[40]'(by decide), batch8[14]'(by decide), batch9[8]'(by decide), batch9[13]'(by decide), batch15[26]'(by decide), batch15[28]'(by decide),
  batch15[47]'(by decide), batch17[44]'(by decide), batch17[59]'(by decide), batch18[7]'(by decide), batch18[8]'(by decide), batch19[53]'(by decide),
  batch20[2]'(by decide), batch20[10]'(by decide), batch27[32]'(by decide), batch27[37]'(by decide), batch27[47]'(by decide), batch27[49]'(by decide),
  batch30[33]'(by decide), batch33[37]'(by decide), batch33[54]'(by decide), batch36[61]'(by decide), batch39[2]'(by decide), batch39[10]'(by decide),
  batch41[10]'(by decide), batch42[57]'(by decide), batch43[0]'(by decide), batch43[2]'(by decide), batch43[3]'(by decide), batch43[4]'(by decide),
  batch43[30]'(by decide), batch43[35]'(by decide), batch43[36]'(by decide), batch47[48]'(by decide), batch59[61]'(by decide), batch59[62]'(by decide),
  batch75[19]'(by decide), batch75[20]'(by decide), batch75[22]'(by decide), batch75[27]'(by decide), batch78[40]'(by decide), batch78[41]'(by decide),
  batch78[43]'(by decide), batch78[49]'(by decide), batch80[38]'(by decide), batch81[1]'(by decide), batch81[3]'(by decide), batch81[36]'(by decide),
  batch85[21]'(by decide), batch85[23]'(by decide), batch85[43]'(by decide), batch87[54]'(by decide), batch89[5]'(by decide), batch89[6]'(by decide),
  batch93[60]'(by decide), batch97[52]'(by decide)
]
  ears := #[]
  accepted := localKeys207.contains
  exactCore := true

private def localIndex207 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901592535575, 2, [0, 1, 3, 4, 6], 23⟩, ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17918743036439, 3, [0, 3, 7, 9], 21⟩, ⟨17901558983223, 3, [0, 1, 4, 9], 35⟩, ⟨17901558983447, 3, [0, 1, 4, 9], 38⟩, ⟨17901559038647, 3, [0, 3, 5, 9], 35⟩,
  ⟨17901559038671, 3, [1, 2, 5, 9], 33⟩, ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559040591, 3, [1, 4, 9], 33⟩, ⟨17901559040599, 3, [0, 2, 3, 9], 39⟩, ⟨17901559040655, 3, [4, 5, 9], 33⟩, ⟨17901559040783, 3, [4, 5, 9], 33⟩,
  ⟨17901559499543, 3, [0, 3, 4, 5], 37⟩, ⟨17901559503383, 2, [0, 3, 4, 5, 9], 26⟩, ⟨17901559507479, 2, [3, 4, 5, 6, 7], 26⟩, ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩, ⟨17901563173391, 3, [4, 6, 8, 9], 44⟩, ⟨17901563234831, 2, [4, 5, 6, 9], 31⟩,
  ⟨17901563429527, 3, [3, 5, 7, 8], 35⟩, ⟨17901563693591, 3, [0, 3, 4, 5], 31⟩, ⟨17901575752471, 3, [0, 6, 8, 9], 30⟩, ⟨17901575756311, 3, [0, 3, 4, 6], 29⟩, ⟨17901575760407, 2, [0, 1, 3, 4, 6], 25⟩, ⟨17901576014343, 2, [0, 1, 3, 4, 6], 25⟩,
  ⟨17901579946519, 3, [3, 4, 6, 8], 31⟩, ⟨17901592594967, 3, [0, 3, 5, 6], 28⟩, ⟨17901626147479, 2, [0, 3, 4, 5, 6], 23⟩, ⟨17901626155543, 2, [3, 4, 6, 7, 8], 23⟩, ⟨17903706458775, 3, [0, 3, 4, 9], 27⟩, ⟨17903706458903, 3, [0, 4, 7, 9], 32⟩,
  ⟨17903706524183, 2, [0, 4, 5, 7, 9], 22⟩, ⟨17905853946391, 3, [0, 3, 7, 9], 41⟩, ⟨17905854204439, 3, [0, 4, 5, 7], 35⟩, ⟨17905858134807, 3, [0, 3, 5, 9], 41⟩, ⟨17905858136599, 3, [0, 3, 9], 23⟩, ⟨17910148981271, 3, [0, 4, 7], 23⟩,
  ⟨17910149235223, 3, [3, 4, 7, 9], 33⟩, ⟨17910153167383, 3, [0, 3, 6, 9], 21⟩, ⟨18451314789015, 2, [0, 2, 3, 5, 6], 18⟩, ⟨18451314792983, 3, [0, 4, 8], 26⟩, ⟨18451314852631, 3, [5, 7, 8], 25⟩, ⟨18451314854423, 3, [0, 7, 8], 22⟩,
  ⟨19001070670359, 3, [0, 3, 8], 19⟩, ⟨20100582298135, 2, [0, 3, 4, 8, 9], 16⟩, ⟨20100582556183, 2, [0, 3, 4, 7, 8], 16⟩, ⟨22299609678615, 3, [0, 3, 9], 23⟩, ⟨26697652060951, 3, [0, 8, 9], 19⟩, ⟨26697652322839, 3, [4, 5, 7, 8], 16⟩,
  ⟨17901559040919, 3, [0, 3, 4, 5], 35⟩, ⟨17901563181591, 3, [0, 3, 4, 6], 39⟩, ⟨17901563233079, 3, [0, 3, 8, 9], 39⟩, ⟨17901563234871, 3, [0, 4, 5, 9], 29⟩, ⟨17901563234967, 3, [0, 3, 5, 6], 15⟩, ⟨17901563236919, 3, [0, 3, 8, 9], 35⟩,
  ⟨17901563433751, 3, [0, 5, 8, 9], 32⟩, ⟨17901563495191, 3, [0, 5, 6, 7], 31⟩, ⟨17901563499031, 3, [0, 3, 8, 9], 35⟩, ⟨17901626147607, 3, [0, 5, 6], 30⟩, ⟨17910148975255, 3, [0, 3, 4, 7], 32⟩, ⟨17910148975383, 3, [0, 3, 4, 7], 25⟩,
  ⟨19001070668439, 3, [0, 3, 4, 5], 21⟩, ⟨19001070668567, 3, [0, 3, 9], 23⟩, ⟨19001070674455, 2, [0, 3, 4, 8], 18⟩, ⟨19001070930455, 3, [0, 5, 7, 8], 23⟩, ⟨20100582294295, 3, [0, 3, 9], 23⟩, ⟨20100582296215, 3, [0, 2, 3], 21⟩,
  ⟨20100582304279, 2, [0, 2, 3, 4, 6], 17⟩, ⟨20100586490391, 3, [0, 3, 4], 17⟩, ⟨21200098052631, 3, [0, 3, 4, 8], 28⟩, ⟨22299605555735, 3, [0, 3, 7, 8], 20⟩, ⟨22299605559831, 3, [3, 4, 7, 8], 21⟩, ⟨22299609745943, 3, [0, 3, 7, 8], 20⟩,
  ⟨26697652066839, 2, [0, 3, 4, 8, 9], 15⟩, ⟨26697652070935, 2, [3, 4, 6, 7, 8], 15⟩, ⟨26697656257047, 3, [0, 3, 8], 15⟩, ⟨27797163624983, 3, [0, 3, 8], 26⟩, ⟨17901563239063, 3, [0, 3, 4, 9], 33⟩, ⟨17901563239191, 3, [0, 3, 4, 9], 29⟩,
  ⟨17910153167383, 3, [0, 3, 6, 7], 28⟩, ⟨26697656257047, 3, [3, 6, 7, 8], 17⟩
]

private theorem localIndexSound207 : checkSeedIndex localPlan207 localIndex207 = true :=
  index_of_summary_map localPlan207 (by decide +kernel)

private def localTags207 : Array Nat :=
  #[
  2298771080231360411963252728277938890506173618462261260, 4501768496800599000376152045404177440928872420400037913, 392516466729411142777365789205682258480541625341568290890, 2969248110027757063384222011152649063039624188950351909,
  396539311368763503323689337081880083478494295833966608416, 1819864853576683111973706290810417059815490139714031679, 4118643150060188369397556847851211903877053527262560280, 392324884324932543129231030305493676778557124270633844783,
  1245159935487556992208527087211775772503390405062955030, 3927078284404074068174510350563953649944489787382759442, 395102541262408501392170656274168380933472982060197675050, 4405930526062884770571539437649778274180115863323611193,
  3735507572652208823695905100241729135252973076922302469, 397880144123208871777292642488870262764634253182422810664, 383128361289639491002532172266479133081845044461965346, 383128361245039361423075165506059441470664420159914030,
  670475569723399129628452227899198155427211980604637230, 2969248110027757063383897408405693854028420031537414152, 396443527475013629238199369563851916678768294364614557728, 397018194302002693262040079480303413612118451622160830506,
  397113899276136019696384018005145052519713241477388701749, 383128269899792551393094394993080790021038600115195915, 4405930526062884770592305213371867698806886147543334958, 438356086793
]

private theorem localCoverage207 :
    indexedCliqueCoverage localPlan207 localIndex207 17901563234823 34976323959807 localTags207 = true := by decide +kernel

theorem localCovered207 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901563234823 x) (upper : packedSubset x 34976323959807)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan207 localIndex207 localIndexSound207
    localCoverage207 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows207 kept (equal rfl ▸ correct) noClique

private def localKeys208 : List Nat := []

private def localRows208 : List LiftReceipt := []

private theorem alignedRows208 :
    localRows208.map (fun row => row.record.core) = localKeys208 := by rfl

private def localPlan208 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch2[3]'(by decide), batch2[7]'(by decide), batch2[11]'(by decide), batch2[15]'(by decide), batch2[18]'(by decide), batch2[20]'(by decide),
  batch2[21]'(by decide), batch4[11]'(by decide), batch4[13]'(by decide), batch4[15]'(by decide), batch4[17]'(by decide), batch4[23]'(by decide),
  batch4[25]'(by decide), batch4[26]'(by decide), batch4[57]'(by decide), batch4[59]'(by decide), batch4[60]'(by decide), batch4[61]'(by decide),
  batch4[62]'(by decide), batch41[11]'(by decide)
]
  ears := #[]
  accepted := localKeys208.contains
  exactCore := true

private def localIndex208 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901559038671, 3, [1, 2, 5, 9], 33⟩, ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559039575, 3, [0, 4, 9], 33⟩, ⟨17901559039767, 3, [0, 3, 5], 32⟩, ⟨17901559040591, 3, [1, 4, 9], 33⟩, ⟨17901559040655, 3, [4, 5, 9], 33⟩,
  ⟨17901559040783, 3, [4, 5, 9], 33⟩, ⟨17901563168535, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩, ⟨17901563169423, 3, [6, 8, 9], 43⟩, ⟨17901563170319, 3, [4, 6, 8, 9], 38⟩, ⟨17901563171471, 3, [6, 8, 9], 37⟩,
  ⟨17901563172367, 3, [4, 6, 8, 9], 36⟩, ⟨17901563172375, 3, [3, 4, 6, 8], 35⟩, ⟨17901563232847, 3, [1, 8, 9], 43⟩, ⟨17901563232911, 3, [5, 8, 9], 43⟩, ⟨17901563233039, 3, [5, 8, 9], 43⟩, ⟨17901563233807, 3, [1, 8, 9], 35⟩,
  ⟨17901563233815, 3, [0, 2, 4, 9], 31⟩, ⟨17901559041687, 3, [0, 2, 4, 9], 33⟩
]

private theorem localIndexSound208 : checkSeedIndex localPlan208 localIndex208 = true :=
  index_of_summary_map localPlan208 (by decide +kernel)

private def localTags208 : Array Nat :=
  #[
  383128361445749130751153062226052076295948949990932491, 4405930526064280949159037285756967134420002083891773486, 4405930526064280608793593615081946428988889080016080899, 766258001078234398006808674473351898229989981226405889,
  287354697538308901390190461668766424557835485891002371, 287354606082955585540192008398247985408813492469628932, 9679880580328910913260269564805285416641464985700925444, 4405930526064279247747202681064649817546947293941727244,
  392989392489960895359738011840536934450306590135103655939, 392414706662136187037848438061618270936327293377440059401, 373668646920
]

private theorem localCoverage208 :
    indexedCliqueCoverage localPlan208 localIndex208 17901563233799 34976323960831 localTags208 = true := by decide +kernel

theorem localCovered208 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901563233799 x) (upper : packedSubset x 34976323960831)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan208 localIndex208 localIndexSound208
    localCoverage208 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows208 kept (equal rfl ▸ correct) noClique

private def localKeys209 : List Nat := [17901563363863, 17901563364119, 17901563365911, 17901563367959, 17901563626007, 17901563628055]

private def localRows209 : List LiftReceipt := [liftRows103[28]'(by decide), liftRows103[30]'(by decide), liftRows104[0]'(by decide), liftRows103[31]'(by decide), liftRows103[29]'(by decide), liftRows104[1]'(by decide)]

private theorem alignedRows209 :
    localRows209.map (fun row => row.record.core) = localKeys209 := by rfl

private def localPlan209 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[22]'(by decide), batch0[34]'(by decide), batch0[61]'(by decide), batch2[2]'(by decide), batch2[3]'(by decide), batch2[7]'(by decide),
  batch2[11]'(by decide), batch2[15]'(by decide), batch2[18]'(by decide), batch2[19]'(by decide), batch2[20]'(by decide), batch2[21]'(by decide),
  batch2[26]'(by decide), batch2[34]'(by decide), batch3[51]'(by decide), batch4[11]'(by decide), batch4[13]'(by decide), batch4[15]'(by decide),
  batch4[16]'(by decide), batch4[17]'(by decide), batch4[23]'(by decide), batch4[25]'(by decide), batch4[26]'(by decide), batch4[55]'(by decide),
  batch4[56]'(by decide), batch4[57]'(by decide), batch4[58]'(by decide), batch4[59]'(by decide), batch4[60]'(by decide), batch4[61]'(by decide),
  batch4[62]'(by decide), batch4[63]'(by decide), batch5[0]'(by decide), batch5[1]'(by decide), batch5[9]'(by decide), batch5[24]'(by decide),
  batch5[36]'(by decide), batch5[40]'(by decide), batch7[7]'(by decide), batch7[11]'(by decide), batch7[17]'(by decide), batch7[18]'(by decide),
  batch7[46]'(by decide), batch8[8]'(by decide), batch8[14]'(by decide), batch8[16]'(by decide), batch8[23]'(by decide), batch9[7]'(by decide),
  batch9[18]'(by decide), batch9[20]'(by decide), batch9[23]'(by decide), batch15[39]'(by decide), batch15[44]'(by decide), batch15[47]'(by decide),
  batch15[59]'(by decide), batch17[43]'(by decide), batch17[53]'(by decide), batch17[59]'(by decide), batch17[62]'(by decide), batch18[7]'(by decide),
  batch18[8]'(by decide), batch18[10]'(by decide), batch19[58]'(by decide), batch19[61]'(by decide), batch21[38]'(by decide), batch27[47]'(by decide),
  batch27[49]'(by decide), batch27[58]'(by decide), batch27[61]'(by decide), batch30[33]'(by decide), batch30[39]'(by decide), batch30[40]'(by decide),
  batch30[43]'(by decide), batch33[37]'(by decide), batch33[45]'(by decide), batch33[47]'(by decide), batch33[54]'(by decide), batch36[61]'(by decide),
  batch37[1]'(by decide), batch39[2]'(by decide), batch39[6]'(by decide), batch39[10]'(by decide), batch39[20]'(by decide), batch41[10]'(by decide),
  batch41[56]'(by decide), batch41[61]'(by decide), batch43[0]'(by decide), batch43[4]'(by decide), batch43[5]'(by decide), batch43[6]'(by decide),
  batch43[13]'(by decide), batch43[26]'(by decide), batch43[27]'(by decide), batch43[28]'(by decide), batch43[30]'(by decide), batch43[34]'(by decide),
  batch43[35]'(by decide), batch43[36]'(by decide), batch43[42]'(by decide), batch43[49]'(by decide), batch62[33]'(by decide), batch81[22]'(by decide),
  batch89[12]'(by decide), batch89[13]'(by decide), batch89[14]'(by decide), batch89[15]'(by decide), batch89[16]'(by decide), batch89[17]'(by decide),
  batch89[21]'(by decide)
]
  ears := #[]
  accepted := localKeys209.contains
  exactCore := true

private def localIndex209 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901563232783, 3, [1, 5, 9], 25⟩, ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17918743036439, 3, [0, 3, 7, 9], 21⟩, ⟨17901559038647, 3, [0, 3, 5, 9], 35⟩, ⟨17901559038671, 3, [1, 2, 5, 9], 33⟩, ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩,
  ⟨17901559039575, 3, [0, 4, 9], 33⟩, ⟨17901559039767, 3, [0, 3, 5], 32⟩, ⟨17901559040591, 3, [1, 4, 9], 33⟩, ⟨17901559040599, 3, [0, 2, 3, 9], 39⟩, ⟨17901559040655, 3, [4, 5, 9], 33⟩, ⟨17901559040783, 3, [4, 5, 9], 33⟩,
  ⟨17901559042647, 3, [0, 2, 3, 9], 39⟩, ⟨17901559046935, 3, [0, 3, 4, 9], 33⟩, ⟨17901559630359, 3, [0, 3, 5, 7], 33⟩, ⟨17901563168535, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩, ⟨17901563169423, 3, [6, 8, 9], 43⟩,
  ⟨17901563169551, 2, [1, 6, 8, 9], 31⟩, ⟨17901563170319, 3, [4, 6, 8, 9], 38⟩, ⟨17901563171471, 3, [6, 8, 9], 37⟩, ⟨17901563172367, 3, [4, 6, 8, 9], 36⟩, ⟨17901563172375, 3, [3, 4, 6, 8], 35⟩, ⟨17901563232799, 2, [1, 2, 5, 9], 30⟩,
  ⟨17901563232815, 2, [1, 5, 6, 9], 29⟩, ⟨17901563232847, 3, [1, 8, 9], 43⟩, ⟨17901563232855, 3, [0, 3, 5], 31⟩, ⟨17901563232911, 3, [5, 8, 9], 43⟩, ⟨17901563233039, 3, [5, 8, 9], 43⟩, ⟨17901563233807, 3, [1, 8, 9], 35⟩,
  ⟨17901563233815, 3, [0, 2, 4, 9], 31⟩, ⟨17901563234831, 2, [4, 5, 6, 9], 31⟩, ⟨17901563236879, 2, [4, 5, 6, 9], 31⟩, ⟨17901563240975, 2, [1, 4, 8, 9], 28⟩, ⟨17901563299351, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17901563494927, 2, [1, 5, 8, 9], 27⟩,
  ⟨17901563695639, 3, [0, 3, 5, 9], 31⟩, ⟨17901563757071, 3, [1, 8, 9], 43⟩, ⟨17901575815959, 3, [0, 5, 8, 9], 34⟩, ⟨17901575819799, 3, [0, 4, 8, 9], 34⟩, ⟨17901575883287, 2, [0, 4, 6, 8, 9], 25⟩, ⟨17901575946767, 3, [4, 5, 8], 32⟩,
  ⟨17901580075543, 2, [0, 3, 4, 8, 9], 25⟩, ⟨17901592592951, 3, [0, 3, 9], 27⟩, ⟨17901592594967, 3, [0, 3, 5, 6], 28⟩, ⟨17901592597015, 3, [0, 3, 6, 9], 32⟩, ⟨17901592723991, 3, [0, 3, 5, 9], 37⟩, ⟨17901626147383, 2, [0, 4, 5, 6, 9], 23⟩,
  ⟨17901626213143, 3, [0, 8, 9], 26⟩, ⟨17901626214935, 3, [3, 4, 6, 9], 25⟩, ⟨17901626278423, 3, [4, 5, 6, 9], 35⟩, ⟨17903706522167, 3, [0, 5, 7, 9], 31⟩, ⟨17903706522391, 3, [0, 5, 7, 9], 41⟩, ⟨17903706524183, 2, [0, 4, 5, 7, 9], 22⟩,
  ⟨17903706653207, 3, [0, 5, 7, 9], 25⟩, ⟨17905853944599, 3, [0, 3, 7, 9], 29⟩, ⟨17905854009879, 3, [0, 3, 7, 9], 39⟩, ⟨17905854204439, 3, [0, 4, 5, 7], 35⟩, ⟨17905854333463, 3, [0, 5, 7, 9], 33⟩, ⟨17905858134807, 3, [0, 3, 5, 9], 41⟩,
  ⟨17905858136599, 3, [0, 3, 9], 23⟩, ⟨17905858265623, 3, [0, 3, 5, 9], 39⟩, ⟨17910149042711, 3, [0, 6, 7, 9], 28⟩, ⟨17910149104151, 3, [0, 3, 7, 9], 37⟩, ⟨17918738973463, 3, [0, 5, 7, 9], 27⟩, ⟨18451314852631, 3, [5, 7, 8], 25⟩,
  ⟨18451314854423, 3, [0, 7, 8], 22⟩, ⟨18451314922007, 2, [0, 1, 4, 6, 7], 18⟩, ⟨18451314983447, 3, [0, 5, 8, 9], 21⟩, ⟨19001070670359, 3, [0, 3, 8], 19⟩, ⟨19001070732055, 3, [0, 3, 5, 9], 33⟩, ⟨19001070733847, 3, [0, 3, 8], 19⟩,
  ⟨19001070797335, 3, [0, 3, 5, 7], 25⟩, ⟨20100582298135, 2, [0, 3, 4, 8, 9], 16⟩, ⟨20100582361623, 3, [4, 7, 8], 18⟩, ⟨20100582425111, 3, [4, 7, 8], 18⟩, ⟨20100582556183, 2, [0, 3, 4, 7, 8], 16⟩, ⟨22299609678615, 3, [0, 3, 9], 23⟩,
  ⟨22299609809431, 3, [0, 5, 7, 8], 17⟩, ⟨26697652060951, 3, [0, 8, 9], 19⟩, ⟨26697652191767, 3, [0, 5, 8], 15⟩, ⟨26697652322839, 3, [4, 5, 7, 8], 16⟩, ⟨26697656320535, 3, [0, 3, 8], 17⟩, ⟨17901559040919, 3, [0, 3, 4, 5], 35⟩,
  ⟨17901559169751, 3, [0, 3, 5, 9], 41⟩, ⟨17901559173783, 3, [0, 3, 5, 9], 33⟩, ⟨17901563233079, 3, [0, 3, 8, 9], 39⟩, ⟨17901563236919, 3, [0, 3, 8, 9], 35⟩, ⟨17901563241015, 2, [0, 4, 5, 6, 9], 29⟩, ⟨17901563245079, 3, [0, 3, 4], 37⟩,
  ⟨17901563298711, 3, [0, 3, 5, 9], 41⟩, ⟨17901563363895, 3, [0, 3, 8, 9], 23⟩, ⟨17901563363991, 3, [0, 3, 5, 9], 29⟩, ⟨17901563372055, 3, [0, 4, 7], 28⟩, ⟨17901563433751, 3, [0, 5, 8, 9], 32⟩, ⟨17901563494967, 3, [0, 5, 8, 9], 35⟩,
  ⟨17901563495191, 3, [0, 5, 6, 7], 31⟩, ⟨17901563499031, 3, [0, 3, 8, 9], 35⟩, ⟨17901563757111, 3, [0, 5, 6, 9], 41⟩, ⟨17901563888151, 3, [0, 3, 5, 7], 33⟩, ⟨17918739300887, 3, [0, 5, 7, 9], 23⟩, ⟨22299605879319, 3, [0, 4, 5, 7], 20⟩,
  ⟨17901563365943, 3, [0, 3, 8, 9], 35⟩, ⟨17901563366039, 3, [0, 3, 5, 9], 37⟩, ⟨17901563366167, 3, [0, 3, 6, 7], 31⟩, ⟨17901563368215, 3, [0, 3, 9], 19⟩, ⟨17901563372183, 3, [0, 4, 5, 9], 35⟩, ⟨17901563374103, 3, [0, 4, 6, 7], 35⟩,
  ⟨17901563634199, 3, [0, 5, 6, 7], 33⟩
]

private theorem localIndexSound209 : checkSeedIndex localPlan209 localIndex209 = true :=
  index_of_summary_map localPlan209 (by decide +kernel)

private def localTags209 : Array Nat :=
  #[
  1724076483106929646393377957452219438838469925161074698, 4022860717232131899340382847367440085295850725666455571, 397113972351373986715151405722196477591246808465676369963, 3735507572652208823695905100241729135252991017271037998,
  398359048980398488484925871203547195570867300278081224744, 1819864762099055231955031458789183752784237522717118522, 400753709183322723747400936486668820100154843281816616984, 394623636405352705149056967564573701522097781763064791044,
  2969248110027757063383897408405693854028420031537418263, 399508530248914610818529123609621946804178468386983968800, 393570137797037806438833742909779235716834921483186802758, 394910935475799310986124110049300050584358424625014378582,
  394719407055045412703028045641955905653290436263827210243, 6806441212522569093797452560710629737641545767919550467, 2394559359065967566777140790297240270102682377398976518, 400172966800141129026869637852686701822709380734911447066,
  395773016830234957653966817561596640055802821240024535118, 2298771080231360411963252728277938891665868458567471201, 398454922026350371083722578426072967403164700153357139993, 772275096448411735070640836900233796666068082298916926,
  766258092735695703466588206054695218648886890681597955, 287354697828219269535822404385657928658870532252631043, 4405930526062884749282794308122011929549270605584269316, 3735507572652208823695905100241729135252973076922302469,
  398359048980353886654241250739468334769138480256146538536, 3065036388862362857052744228580632881087215938114490428, 399221185873992641427530208710916294887513599511451795489, 395294204049700153184684677321915978120983696990665969730,
  402184365735156228488636022332630634546793805309112745987, 393180954432569131445780408712572843340326084768788844554, 393857353467780515594851865981504340643217937913333616648, 395102536786268434241229305213482737867906971502774714439,
  293368777265162796615065222996182323479733680870785027, 293365853637467269250371367663440834039835743193268228, 574789686343725617644226225059189618337531296587055108, 394336267093310929848506684198124758426318730626203123719,
  676482431546459536112142719267019113377450047807094792, 393468297346481485606722606227615636935981496988392947720, 293357085252064149391719593517444646817021845580353556, 383128361445754575269023797241467491445703218475958276,
  383128361423444302164219387822954797528029046965731374, 2767039494740301381678
]

private theorem localCoverage209 :
    indexedCliqueCoverage localPlan209 localIndex209 17901563363847 34976324091903 localTags209 = true := by decide +kernel

theorem localCovered209 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901563363847 x) (upper : packedSubset x 34976324091903)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan209 localIndex209 localIndexSound209
    localCoverage209 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows209 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8

namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys210 : List Nat := [17901563200015, 17901563200023, 17901563202071, 17901563462167, 17901563464215]

private def localRows210 : List LiftReceipt := [liftRows104[4]'(by decide), liftRows104[2]'(by decide), liftRows104[5]'(by decide), liftRows104[3]'(by decide), liftRows104[6]'(by decide)]

private theorem alignedRows210 :
    localRows210.map (fun row => row.record.core) = localKeys210 := by rfl

private def localPlan210 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[34]'(by decide), batch0[52]'(by decide), batch0[55]'(by decide), batch0[60]'(by decide), batch0[61]'(by decide), batch1[11]'(by decide),
  batch1[20]'(by decide), batch1[23]'(by decide), batch3[31]'(by decide), batch3[56]'(by decide), batch4[11]'(by decide), batch4[13]'(by decide),
  batch4[15]'(by decide), batch4[16]'(by decide), batch4[17]'(by decide), batch4[22]'(by decide), batch4[23]'(by decide), batch4[24]'(by decide),
  batch4[25]'(by decide), batch4[26]'(by decide), batch4[27]'(by decide), batch4[39]'(by decide), batch4[40]'(by decide), batch4[41]'(by decide),
  batch4[42]'(by decide), batch4[43]'(by decide), batch4[44]'(by decide), batch4[45]'(by decide), batch4[46]'(by decide), batch4[47]'(by decide),
  batch4[48]'(by decide), batch4[49]'(by decide), batch4[50]'(by decide), batch4[51]'(by decide), batch4[52]'(by decide), batch4[53]'(by decide),
  batch4[54]'(by decide), batch5[23]'(by decide), batch5[34]'(by decide), batch5[36]'(by decide), batch5[38]'(by decide), batch5[39]'(by decide),
  batch6[59]'(by decide), batch7[22]'(by decide), batch7[40]'(by decide), batch7[43]'(by decide), batch7[44]'(by decide), batch8[41]'(by decide),
  batch8[42]'(by decide), batch9[14]'(by decide), batch9[40]'(by decide), batch16[24]'(by decide), batch16[25]'(by decide), batch17[59]'(by decide),
  batch18[8]'(by decide), batch18[9]'(by decide), batch20[9]'(by decide), batch28[8]'(by decide), batch28[11]'(by decide), batch30[58]'(by decide),
  batch30[59]'(by decide), batch33[39]'(by decide), batch37[0]'(by decide), batch39[3]'(by decide), batch39[19]'(by decide), batch41[32]'(by decide),
  batch42[57]'(by decide), batch42[58]'(by decide), batch42[59]'(by decide), batch42[60]'(by decide), batch42[61]'(by decide), batch42[62]'(by decide),
  batch42[63]'(by decide), batch43[32]'(by decide), batch43[33]'(by decide)
]
  ears := #[]
  accepted := localKeys210.contains
  exactCore := true

private def localIndex210 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17905858134543, 3, [3, 8, 9], 24⟩, ⟨17910153101839, 3, [2, 6, 9], 20⟩, ⟨17918743036431, 3, [8, 9], 22⟩, ⟨17918743036439, 3, [0, 3, 7, 9], 21⟩, ⟨18451318981135, 3, [1, 4, 8], 24⟩,
  ⟨20100586422799, 3, [6, 8, 9], 21⟩, ⟨22299609678351, 3, [2, 3, 8], 24⟩, ⟨17901559503383, 2, [0, 3, 4, 5, 9], 26⟩, ⟨17901563167327, 3, [1, 8, 9], 33⟩, ⟨17901563168535, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩,
  ⟨17901563169423, 3, [6, 8, 9], 43⟩, ⟨17901563169551, 2, [1, 6, 8, 9], 31⟩, ⟨17901563170319, 3, [4, 6, 8, 9], 38⟩, ⟨17901563171415, 3, [0, 3, 8, 9], 36⟩, ⟨17901563171471, 3, [6, 8, 9], 37⟩, ⟨17901563171599, 3, [6, 8, 9], 32⟩,
  ⟨17901563172367, 3, [4, 6, 8, 9], 36⟩, ⟨17901563172375, 3, [3, 4, 6, 8], 35⟩, ⟨17901563173391, 3, [4, 6, 8, 9], 44⟩, ⟨17901563200031, 2, [1, 5, 8, 9], 30⟩, ⟨17901563200047, 2, [1, 3, 8, 9], 29⟩, ⟨17901563200055, 3, [0, 5, 8, 9], 27⟩,
  ⟨17901563200079, 3, [3, 8, 9], 30⟩, ⟨17901563200087, 3, [3, 5, 8, 9], 45⟩, ⟨17901563200143, 3, [1, 5, 8], 35⟩, ⟨17901563200151, 3, [0, 3, 5, 9], 33⟩, ⟨17901563200271, 3, [1, 5, 8, 9], 46⟩, ⟨17901563200279, 3, [0, 3, 5, 9], 53⟩,
  ⟨17901563201039, 3, [1, 3, 8, 9], 33⟩, ⟨17901563201047, 2, [3, 6, 7, 8], 30⟩, ⟨17901563202063, 3, [3, 4, 9], 32⟩, ⟨17901563204111, 3, [4, 6, 8, 9], 44⟩, ⟨17901563204119, 3, [0, 3, 8, 9], 23⟩, ⟨17901563208207, 2, [1, 3, 4, 8], 28⟩,
  ⟨17901563208215, 3, [0, 4, 7], 28⟩, ⟨17901563462159, 3, [5, 8, 9], 40⟩, ⟨17901563693591, 3, [0, 3, 4, 5], 31⟩, ⟨17901563695639, 3, [0, 3, 5, 9], 31⟩, ⟨17901563724303, 2, [1, 3, 5, 8, 9], 26⟩, ⟨17901563724311, 3, [0, 3, 5, 9], 33⟩,
  ⟨17901575756311, 3, [0, 3, 4, 6], 29⟩, ⟨17901576014343, 2, [0, 1, 3, 4, 6], 25⟩, ⟨17901579946519, 3, [3, 4, 6, 8], 31⟩, ⟨17901579977231, 3, [4, 5, 8], 25⟩, ⟨17901579977239, 2, [0, 5, 6, 8], 25⟩, ⟨17901596754447, 3, [3, 8, 9], 30⟩,
  ⟨17901596754455, 3, [3, 5, 8, 9], 33⟩, ⟨17901626114583, 3, [9], 29⟩, ⟨17901630308879, 3, [3, 8, 9], 32⟩, ⟨17903710683663, 2, [3, 7, 8, 9], 22⟩, ⟨17903710683671, 2, [0, 5, 7, 9], 22⟩, ⟨17905854204439, 3, [0, 4, 5, 7], 35⟩,
  ⟨17905858136599, 3, [0, 3, 9], 23⟩, ⟨17905858167319, 2, [0, 2, 3, 5, 9], 21⟩, ⟨17910153134615, 2, [0, 3, 7, 9], 20⟩, ⟨18451318983191, 3, [3, 4, 8], 20⟩, ⟨18451319013895, 3, [2, 5, 8], 24⟩, ⟨19001074827791, 2, [1, 2, 3, 5, 6], 17⟩,
  ⟨19001074827799, 2, [0, 2, 3, 5, 9], 17⟩, ⟨20100582261271, 3, [2, 3, 8], 19⟩, ⟨22299609711127, 3, [0, 5, 7, 8], 22⟩, ⟨26697652027927, 3, [0, 5, 8], 17⟩, ⟨26697656222223, 3, [5, 6, 8], 17⟩, ⟨17901559013943, 2, [0, 1, 4, 5, 9], 29⟩,
  ⟨17901563181591, 3, [0, 3, 4, 6], 39⟩, ⟨17901563201103, 3, [1, 4, 5, 8], 37⟩, ⟨17901563202103, 3, [0, 3, 8, 9], 34⟩, ⟨17901563204151, 3, [0, 3, 8, 9], 31⟩, ⟨17901563206167, 3, [0, 3, 8, 9], 26⟩, ⟨17901563210263, 3, [0, 2, 4, 9], 35⟩,
  ⟨17901563212311, 2, [0, 4, 8, 9], 29⟩, ⟨17901563462199, 3, [0, 5, 8, 9], 34⟩, ⟨17901563466263, 3, [0, 5, 8, 9], 34⟩
]

private theorem localIndexSound210 : checkSeedIndex localPlan210 localIndex210 = true :=
  index_of_summary_map localPlan210 (by decide +kernel)

private def localTags210 : Array Nat :=
  #[
  1724076483106929646393377957452219438838469925161074698, 4022860717232131899340382847367440085295850725666455571, 397018188456932787146540804241632396425965844569808371755, 3735507572652208823695905100241729135252990768163196976,
  397688585104049925235753528080169833512596476657255645224, 398550714688618029358981683442152706377278780433157591095, 3256601254607680139049144342970379946981235082668605444, 392612195086455588093014754772008117046731685461785837607,
  293360007989119943723381740694470787458408458313863170, 383128361646458900079230958946044712280101259548950532, 393186908590241018827253457987144945501076095951613657134, 6806473364242846406948346276426342173127586590245519363,
  2394559359065967566777140790297240270102682377398976518, 383128361802578429731333720753211857448550548371537946, 4405930526064281289488134878422244046451383986919637038, 4405930526064287074226064972073704992277326735892025371,
  670475568406283484730755300143509095099565956533063695, 2969248110027757063383897408405693854028420031537414152, 398167574727775586180745306935328364031904403031989485600, 2298771172022632015934821750601331268036367584335564860,
  4501768496800599000376152045404177440928872420400037913, 396443496781874987154250521722717562864066009811505778751, 772253172651326706218540706652793589464811997084717094, 766258092557270005501061806491528449150190817751859203,
  287354697516015642403732099173426882083184249296650243, 478972085685111491453983000340980918785335452689629188, 293358547513327440898359199073610287782881411147628557, 670615963908698387630894467353666540406261596545744900,
  772250249335841611633275575289538529302704161011466248, 287354606081560066311760018626467294334680166729777155, 772275094752172510990231922236105649636299660856262660, 766258092869474653480252874519149885853358570709712899,
  287354697895123206543248878502583175116763046110035971, 394138764145610311982254375599576652460853169588253097988, 393857368082796888903881048018355085749921084099556216850, 394048924179398575687564168577044485303407318873671991299,
  766258001078214300603935503365930614346545125497765989, 287354697560612028565289531379546423351290566774358019, 287354606082955925838135819912315931669293948331753476, 127152851619124208934251506240163808093524808564740
]

private theorem localCoverage210 :
    indexedCliqueCoverage localPlan210 localIndex210 17901563200007 34976323928063 localTags210 = true := by decide +kernel

theorem localCovered210 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901563200007 x) (upper : packedSubset x 34976323928063)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan210 localIndex210 localIndexSound210
    localCoverage210 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows210 kept (equal rfl ▸ correct) noClique

private def localKeys211 : List Nat := [17901563331095, 17901563333143, 17901563593239, 17901563595287]

private def localRows211 : List LiftReceipt := [liftRows104[7]'(by decide), liftRows104[9]'(by decide), liftRows104[8]'(by decide), liftRows104[10]'(by decide)]

private theorem alignedRows211 :
    localRows211.map (fun row => row.record.core) = localKeys211 := by rfl

private def localPlan211 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[23]'(by decide), batch0[34]'(by decide), batch0[52]'(by decide), batch0[60]'(by decide), batch0[61]'(by decide), batch1[11]'(by decide),
  batch1[20]'(by decide), batch1[23]'(by decide), batch3[51]'(by decide), batch4[11]'(by decide), batch4[13]'(by decide), batch4[15]'(by decide),
  batch4[16]'(by decide), batch4[17]'(by decide), batch4[22]'(by decide), batch4[23]'(by decide), batch4[27]'(by decide), batch4[39]'(by decide),
  batch4[40]'(by decide), batch4[43]'(by decide), batch4[44]'(by decide), batch4[45]'(by decide), batch4[46]'(by decide), batch4[47]'(by decide),
  batch4[49]'(by decide), batch4[51]'(by decide), batch4[53]'(by decide), batch4[54]'(by decide), batch5[4]'(by decide), batch5[8]'(by decide),
  batch5[23]'(by decide), batch5[38]'(by decide), batch5[39]'(by decide), batch7[17]'(by decide), batch7[44]'(by decide), batch7[45]'(by decide),
  batch8[41]'(by decide), batch8[42]'(by decide), batch9[14]'(by decide), batch9[40]'(by decide), batch15[56]'(by decide), batch16[24]'(by decide),
  batch16[25]'(by decide), batch17[59]'(by decide), batch17[62]'(by decide), batch18[8]'(by decide), batch18[9]'(by decide), batch20[9]'(by decide),
  batch28[8]'(by decide), batch28[11]'(by decide), batch30[40]'(by decide), batch30[48]'(by decide), batch30[58]'(by decide), batch30[59]'(by decide),
  batch33[39]'(by decide), batch37[0]'(by decide), batch39[3]'(by decide), batch42[59]'(by decide), batch42[62]'(by decide), batch43[23]'(by decide),
  batch43[24]'(by decide), batch43[25]'(by decide), batch60[15]'(by decide), batch89[11]'(by decide), batch89[19]'(by decide), batch98[43]'(by decide)
]
  ears := #[]
  accepted := localKeys211.contains
  exactCore := true

private def localIndex211 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901563298319, 3, [5, 6, 9], 15⟩, ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17905858134543, 3, [3, 8, 9], 24⟩, ⟨17918743036431, 3, [8, 9], 22⟩, ⟨17918743036439, 3, [0, 3, 7, 9], 21⟩, ⟨18451318981135, 3, [1, 4, 8], 24⟩,
  ⟨20100586422799, 3, [6, 8, 9], 21⟩, ⟨22299609678351, 3, [2, 3, 8], 24⟩, ⟨17901559630359, 3, [0, 3, 5, 7], 33⟩, ⟨17901563168535, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩, ⟨17901563169423, 3, [6, 8, 9], 43⟩,
  ⟨17901563169551, 2, [1, 6, 8, 9], 31⟩, ⟨17901563170319, 3, [4, 6, 8, 9], 38⟩, ⟨17901563171415, 3, [0, 3, 8, 9], 36⟩, ⟨17901563171471, 3, [6, 8, 9], 37⟩, ⟨17901563173391, 3, [4, 6, 8, 9], 44⟩, ⟨17901563200031, 2, [1, 5, 8, 9], 30⟩,
  ⟨17901563200047, 2, [1, 3, 8, 9], 29⟩, ⟨17901563200087, 3, [3, 5, 8, 9], 45⟩, ⟨17901563200143, 3, [1, 5, 8], 35⟩, ⟨17901563200151, 3, [0, 3, 5, 9], 33⟩, ⟨17901563200271, 3, [1, 5, 8, 9], 46⟩, ⟨17901563200279, 3, [0, 3, 5, 9], 53⟩,
  ⟨17901563201047, 2, [3, 6, 7, 8], 30⟩, ⟨17901563204111, 3, [4, 6, 8, 9], 44⟩, ⟨17901563208207, 2, [1, 3, 4, 8], 28⟩, ⟨17901563208215, 3, [0, 4, 7], 28⟩, ⟨17901563298383, 3, [1, 8, 9], 35⟩, ⟨17901563299343, 3, [4, 8, 9], 32⟩,
  ⟨17901563462159, 3, [5, 8, 9], 40⟩, ⟨17901563724303, 2, [1, 3, 5, 8, 9], 26⟩, ⟨17901563724311, 3, [0, 3, 5, 9], 33⟩, ⟨17901575883287, 2, [0, 4, 6, 8, 9], 25⟩, ⟨17901579977239, 2, [0, 5, 6, 8], 25⟩, ⟨17901580075535, 2, [1, 6, 8, 9], 25⟩,
  ⟨17901596754447, 3, [3, 8, 9], 30⟩, ⟨17901596754455, 3, [3, 5, 8, 9], 33⟩, ⟨17901626114583, 3, [9], 29⟩, ⟨17901630308879, 3, [3, 8, 9], 32⟩, ⟨17903706589719, 3, [0, 4, 7, 9], 36⟩, ⟨17903710683663, 2, [3, 7, 8, 9], 22⟩,
  ⟨17903710683671, 2, [0, 5, 7, 9], 22⟩, ⟨17905854204439, 3, [0, 4, 5, 7], 35⟩, ⟨17905854333463, 3, [0, 5, 7, 9], 33⟩, ⟨17905858136599, 3, [0, 3, 9], 23⟩, ⟨17905858167319, 2, [0, 2, 3, 5, 9], 21⟩, ⟨17910153134615, 2, [0, 3, 7, 9], 20⟩,
  ⟨18451318983191, 3, [3, 4, 8], 20⟩, ⟨18451319013895, 3, [2, 5, 8], 24⟩, ⟨19001070733847, 3, [0, 3, 8], 19⟩, ⟨19001070993943, 3, [0, 5, 7], 21⟩, ⟨19001074827791, 2, [1, 2, 3, 5, 6], 17⟩, ⟨19001074827799, 2, [0, 2, 3, 5, 9], 17⟩,
  ⟨20100582261271, 3, [2, 3, 8], 19⟩, ⟨22299609711127, 3, [0, 5, 7, 8], 22⟩, ⟨26697652027927, 3, [0, 5, 8], 17⟩, ⟨17901563202103, 3, [0, 3, 8, 9], 34⟩, ⟨17901563210263, 3, [0, 2, 4, 9], 35⟩, ⟨17901563331127, 3, [0, 5, 8, 9], 31⟩,
  ⟨17901563300367, 3, [5, 6, 8, 9], 47⟩, ⟨17901563335191, 3, [0, 3, 8, 9], 31⟩, ⟨17910153232911, 2, [0, 1, 3, 8, 9], 21⟩, ⟨17901563337239, 3, [0, 3, 8, 9], 34⟩, ⟨17901563470359, 3, [0, 2, 5, 9], 35⟩, ⟨17918743300615, 3, [0, 5, 7, 9], 25⟩
]

private theorem localIndexSound211 : checkSeedIndex localPlan211 localIndex211 = true :=
  index_of_summary_map localPlan211 (by decide +kernel)

private def localTags211 : Array Nat :=
  #[
  1724076483106929646393377957452219438838469925161074698, 4022860717232131899340382847367440085295850725666455571, 395964583157370405478062180013836313826326943107526885419, 3735507572652208823695905100241729135252990729507704869,
  396826556362112152983562533348062448087998254728224505896, 478910795188151487797627896649261085008673190819008556, 3831295851486814617343983044943342565509482891107762189, 396060362666191658516301619112298860514106452398094024745,
  394432059756628146549377426199882903910312352184774365220, 676482431680264007303326458116233404566596143133425672, 772266325943055232359498308409393094226938813101572104, 4405930526062884749282794308193413169986012960891600899,
  394330326088218548089549494689918848683244595350030848061, 393659859289089721714017392158554895964869578916129607695, 393761579803984584195719060310738863621595249436294058009, 1819864762097626364784643439009141756063592405925625927,
  4118643150060188369397556847851211903877053527262560280, 395868796339925932949270458128817587144079876969052241967, 3831295851486814617343983044943342565509482891375546401, 396443495321822897240394608508305421958792578843542159401,
  394521888030826784218381938210543177595328317439567007784, 393378466149279573297450225735981977415792146045819424780, 393282682254972180581996992560184837293346368686924496903, 383128269899792550894314210858278236798813354621861896,
  4405930526062884770576729590446863444150696189622157358, 383128361289642553231971016481448194888981104961458197, 1149387734443500514689905177741968614816347659944460334, 393180954432569131467157420739676371532665352404729266182,
  394240477352996987809441778207589496364560489272752738326, 394432039295605223916736572219806167274988303153027874823, 766258001078214300852845591577001887239324461552566280, 287354697538310943084391987299547223255320374953639939,
  287354606082955585550576602115317640665874519487807492, 217765953133299902303662168870282351892763782283268
]

private theorem localCoverage211 :
    indexedCliqueCoverage localPlan211 localIndex211 17901563331079 34976324059135 localTags211 = true := by decide +kernel

theorem localCovered211 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901563331079 x) (upper : packedSubset x 34976324059135)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan211 localIndex211 localIndexSound211
    localCoverage211 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows211 kept (equal rfl ▸ correct) noClique

private def localKeys212 : List Nat := [17901563265559, 17901563267607, 17901563527703, 17901563529751]

private def localRows212 : List LiftReceipt := [liftRows104[11]'(by decide), liftRows104[13]'(by decide), liftRows104[12]'(by decide), liftRows104[14]'(by decide)]

private theorem alignedRows212 :
    localRows212.map (fun row => row.record.core) = localKeys212 := by rfl

private def localPlan212 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[22]'(by decide), batch0[34]'(by decide), batch0[61]'(by decide), batch2[3]'(by decide), batch2[7]'(by decide), batch2[11]'(by decide),
  batch2[15]'(by decide), batch2[18]'(by decide), batch2[19]'(by decide), batch2[20]'(by decide), batch2[21]'(by decide), batch2[26]'(by decide),
  batch4[11]'(by decide), batch4[13]'(by decide), batch4[15]'(by decide), batch4[16]'(by decide), batch4[23]'(by decide), batch4[25]'(by decide),
  batch4[26]'(by decide), batch4[27]'(by decide), batch4[39]'(by decide), batch4[40]'(by decide), batch4[43]'(by decide), batch4[44]'(by decide),
  batch4[45]'(by decide), batch4[46]'(by decide), batch4[47]'(by decide), batch4[49]'(by decide), batch4[51]'(by decide), batch4[53]'(by decide),
  batch4[54]'(by decide), batch4[57]'(by decide), batch4[61]'(by decide), batch4[63]'(by decide), batch5[23]'(by decide), batch5[34]'(by decide),
  batch5[38]'(by decide), batch5[39]'(by decide), batch7[13]'(by decide), batch7[22]'(by decide), batch7[40]'(by decide), batch7[44]'(by decide),
  batch8[14]'(by decide), batch8[17]'(by decide), batch9[14]'(by decide), batch15[47]'(by decide), batch15[52]'(by decide), batch17[59]'(by decide),
  batch18[8]'(by decide), batch18[9]'(by decide), batch19[54]'(by decide), batch27[49]'(by decide), batch27[54]'(by decide), batch30[59]'(by decide),
  batch33[39]'(by decide), batch37[0]'(by decide), batch39[3]'(by decide), batch42[59]'(by decide), batch42[62]'(by decide), batch43[7]'(by decide),
  batch43[8]'(by decide), batch46[28]'(by decide), batch89[19]'(by decide), batch98[43]'(by decide)
]
  ears := #[]
  accepted := localKeys212.contains
  exactCore := true

private def localIndex212 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901563232783, 3, [1, 5, 9], 25⟩, ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17918743036439, 3, [0, 3, 7, 9], 21⟩, ⟨17901559038671, 3, [1, 2, 5, 9], 33⟩, ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559039575, 3, [0, 4, 9], 33⟩,
  ⟨17901559039767, 3, [0, 3, 5], 32⟩, ⟨17901559040591, 3, [1, 4, 9], 33⟩, ⟨17901559040599, 3, [0, 2, 3, 9], 39⟩, ⟨17901559040655, 3, [4, 5, 9], 33⟩, ⟨17901559040783, 3, [4, 5, 9], 33⟩, ⟨17901559042647, 3, [0, 2, 3, 9], 39⟩,
  ⟨17901563168535, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩, ⟨17901563169423, 3, [6, 8, 9], 43⟩, ⟨17901563169551, 2, [1, 6, 8, 9], 31⟩, ⟨17901563171471, 3, [6, 8, 9], 37⟩, ⟨17901563172367, 3, [4, 6, 8, 9], 36⟩,
  ⟨17901563172375, 3, [3, 4, 6, 8], 35⟩, ⟨17901563173391, 3, [4, 6, 8, 9], 44⟩, ⟨17901563200031, 2, [1, 5, 8, 9], 30⟩, ⟨17901563200047, 2, [1, 3, 8, 9], 29⟩, ⟨17901563200087, 3, [3, 5, 8, 9], 45⟩, ⟨17901563200143, 3, [1, 5, 8], 35⟩,
  ⟨17901563200151, 3, [0, 3, 5, 9], 33⟩, ⟨17901563200271, 3, [1, 5, 8, 9], 46⟩, ⟨17901563200279, 3, [0, 3, 5, 9], 53⟩, ⟨17901563201047, 2, [3, 6, 7, 8], 30⟩, ⟨17901563204111, 3, [4, 6, 8, 9], 44⟩, ⟨17901563208207, 2, [1, 3, 4, 8], 28⟩,
  ⟨17901563208215, 3, [0, 4, 7], 28⟩, ⟨17901563232847, 3, [1, 8, 9], 43⟩, ⟨17901563233807, 3, [1, 8, 9], 35⟩, ⟨17901563234831, 2, [4, 5, 6, 9], 31⟩, ⟨17901563462159, 3, [5, 8, 9], 40⟩, ⟨17901563693591, 3, [0, 3, 4, 5], 31⟩,
  ⟨17901563724303, 2, [1, 3, 5, 8, 9], 26⟩, ⟨17901563724311, 3, [0, 3, 5, 9], 33⟩, ⟨17901575848471, 3, [0, 2, 5, 9], 26⟩, ⟨17901576014343, 2, [0, 1, 3, 4, 6], 25⟩, ⟨17901579946519, 3, [3, 4, 6, 8], 31⟩, ⟨17901579977239, 2, [0, 5, 6, 8], 25⟩,
  ⟨17901592594967, 3, [0, 3, 5, 6], 28⟩, ⟨17901592625687, 2, [0, 2, 3, 5, 9], 24⟩, ⟨17901626114583, 3, [9], 29⟩, ⟨17903706524183, 2, [0, 4, 5, 7, 9], 22⟩, ⟨17903706554903, 3, [0, 5, 7, 9], 31⟩, ⟨17905854204439, 3, [0, 4, 5, 7], 35⟩,
  ⟨17905858136599, 3, [0, 3, 9], 23⟩, ⟨17905858167319, 2, [0, 2, 3, 5, 9], 21⟩, ⟨17910149005847, 3, [5, 7, 9], 23⟩, ⟨18451314854423, 3, [0, 7, 8], 22⟩, ⟨18451314885143, 3, [5, 7, 8], 32⟩, ⟨19001074827799, 2, [0, 2, 3, 5, 9], 17⟩,
  ⟨20100582261271, 3, [2, 3, 8], 19⟩, ⟨22299609711127, 3, [0, 5, 7, 8], 22⟩, ⟨26697652027927, 3, [0, 5, 8], 17⟩, ⟨17901563202103, 3, [0, 3, 8, 9], 34⟩, ⟨17901563210263, 3, [0, 2, 4, 9], 35⟩, ⟨17901563265591, 3, [0, 5, 8, 9], 39⟩,
  ⟨17901563269655, 3, [0, 3, 8, 9], 31⟩, ⟨17901580009999, 2, [0, 3, 4, 8], 26⟩, ⟨17901563470359, 3, [0, 2, 5, 9], 35⟩, ⟨17918743300615, 3, [0, 5, 7, 9], 25⟩
]

private theorem localIndexSound212 : checkSeedIndex localPlan212 localIndex212 = true :=
  index_of_summary_map localPlan212 (by decide +kernel)

private def localTags212 : Array Nat :=
  #[
  1245159935487556992208201850657653875567015003570176017, 3927078284404074068174510350563953649944489787382759442, 396730841158403998891898622569664115180844146021599215658, 3256601254607680139049144342970379948139522311664111660,
  392516482805594636454416171737579763932457467726768111655, 389196517247484656844758680323980732946991598045040690, 394240494981982779471568121215451512192723861235926106117, 293362931035606021018086176841494220286287245509656579,
  293374623004103177844370560037008624099201601632075780, 574789685853114667794423250960819230332986247451901956, 394719407055045412703028371750088572382332350685453484039, 676476585740616919287245512796674046314236308351025160,
  772270710113456047090293572340855321412319768633081864, 383128269899792550894309531518674158860704455271383043, 3256601254607680139049144342970379946981235082668605486, 392516481344092999123513253533894931216174448070835568679,
  2969248110027757063384223278822592419065691329900056626, 397497097697979193272503388323165524722181528543964495904, 397784444995929534872563939623132880063916940355815280693, 393186908591176249182863862212391317952093972159218782241,
  392995323264541815781122377570084818688798750637897809923, 6806454364342448436835389035117409374106236837366595587, 383128361490363913500864392967486388430939886958608390, 766258003220480337670036258554262583563318967509057582,
  287354697560609986871088005748765624650427977991192579, 383128269899792550894309531446064638240671508420493316, 4405930526062884770644228102729053460827853620371980334, 4405930526062884749283120178506192793585269373901672472,
  392797830547352659231191147900430057451846191054160072709, 383128361445749130751153062226052076295948949994803223, 4405930526064281289441404206695430597794609519955542062, 287354608179227675885887515616316626874559524756262924,
  9428329053157218118308744527876
]

private theorem localCoverage212 :
    indexedCliqueCoverage localPlan212 localIndex212 17901563265543 34976324124671 localTags212 = true := by decide +kernel

theorem localCovered212 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901563265543 x) (upper : packedSubset x 34976324124671)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan212 localIndex212 localIndexSound212
    localCoverage212 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows212 kept (equal rfl ▸ correct) noClique

private def localKeys213 : List Nat := []

private def localRows213 : List LiftReceipt := []

private theorem alignedRows213 :
    localRows213.map (fun row => row.record.core) = localKeys213 := by rfl

private def localPlan213 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  
]
  ears := #[]
  accepted := localKeys213.contains
  exactCore := true

private def localIndex213 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound213 : checkSeedIndex localPlan213 localIndex213 = true :=
  index_of_summary_map localPlan213 (by decide +kernel)

private def localTags213 : Array Nat :=
  #[
  46
]

private theorem localCoverage213 :
    indexedCliqueCoverage localPlan213 localIndex213 17901571555847 34976332276263 localTags213 = true := by decide +kernel

theorem localCovered213 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901571555847 x) (upper : packedSubset x 34976332276263)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan213 localIndex213 localIndexSound213
    localCoverage213 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows213 kept (equal rfl ▸ correct) noClique

private def localKeys214 : List Nat := [17901571555863, 17901571818007, 17901588333079, 17901605110295, 17901605372439, 17901638664727, 17903719039511, 17903719301655, 17903752593943, 17903752856087, 17910161490455, 17910161752599, 17910195044887, 17910195307031, 17912308974103, 17912309236247, 17912342528535, 17912342790679, 19001083183639, 19001083445783, 19001116738071, 19001117000215, 19003230667287, 19003230929431, 19003264221719, 19003264483863, 19009673118231, 19009673380375, 19009706672663, 19009706934807, 19011820601879, 19011820864023, 19011854156311, 19011854418455, 22299618066967, 22299618329111, 22299651621399, 22299651883543, 22301765550615, 22301765812759, 22301799105047, 22301799367191, 22308208001559, 22308208263703, 22308241555991, 22308241818135, 22310355485207, 22310355747351, 22310389039639, 22310389301783, 23399129694743, 23399129956887, 23399163249175, 23399163511319, 23401277178391, 23401277440535, 23401310732823, 23401310994967, 23407719629335, 23407719891479, 23407753183767, 23407753445911, 23409867112983, 23409867375127, 23409900667415, 23409900929559]

private def localRows214 : List LiftReceipt := [liftRows104[15]'(by decide), liftRows105[17]'(by decide), liftRows105[16]'(by decide), liftRows105[0]'(by decide), liftRows106[1]'(by decide), liftRows104[31]'(by decide), liftRows104[23]'(by decide), liftRows105[25]'(by decide), liftRows105[8]'(by decide), liftRows106[9]'(by decide), liftRows104[19]'(by decide), liftRows105[21]'(by decide), liftRows105[4]'(by decide), liftRows106[5]'(by decide), liftRows104[27]'(by decide), liftRows105[29]'(by decide), liftRows105[12]'(by decide), liftRows106[13]'(by decide), liftRows104[17]'(by decide), liftRows105[19]'(by decide), liftRows105[2]'(by decide), liftRows106[3]'(by decide), liftRows104[25]'(by decide), liftRows105[27]'(by decide), liftRows105[10]'(by decide), liftRows106[11]'(by decide), liftRows104[21]'(by decide), liftRows105[23]'(by decide), liftRows105[6]'(by decide), liftRows106[7]'(by decide), liftRows104[29]'(by decide), liftRows105[31]'(by decide), liftRows105[14]'(by decide), liftRows106[15]'(by decide), liftRows104[16]'(by decide), liftRows105[18]'(by decide), liftRows105[1]'(by decide), liftRows106[2]'(by decide), liftRows104[24]'(by decide), liftRows105[26]'(by decide), liftRows105[9]'(by decide), liftRows106[10]'(by decide), liftRows104[20]'(by decide), liftRows105[22]'(by decide), liftRows105[5]'(by decide), liftRows106[6]'(by decide), liftRows104[28]'(by decide), liftRows105[30]'(by decide), liftRows105[13]'(by decide), liftRows106[14]'(by decide), liftRows104[18]'(by decide), liftRows105[20]'(by decide), liftRows105[3]'(by decide), liftRows106[4]'(by decide), liftRows104[26]'(by decide), liftRows105[28]'(by decide), liftRows105[11]'(by decide), liftRows106[12]'(by decide), liftRows104[22]'(by decide), liftRows105[24]'(by decide), liftRows105[7]'(by decide), liftRows106[8]'(by decide), liftRows104[30]'(by decide), liftRows106[0]'(by decide), liftRows105[15]'(by decide), liftRows106[16]'(by decide)]

private theorem alignedRows214 :
    localRows214.map (fun row => row.record.core) = localKeys214 := by rfl

private def localPlan214 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[34]'(by decide), batch0[54]'(by decide), batch0[61]'(by decide), batch1[0]'(by decide), batch1[24]'(by decide), batch1[31]'(by decide),
  batch1[33]'(by decide), batch6[47]'(by decide), batch16[40]'(by decide), batch17[6]'(by decide), batch18[11]'(by decide), batch18[20]'(by decide),
  batch18[21]'(by decide), batch20[30]'(by decide), batch20[31]'(by decide), batch20[40]'(by decide), batch22[30]'(by decide), batch28[14]'(by decide),
  batch28[15]'(by decide), batch28[24]'(by decide), batch28[26]'(by decide), batch28[44]'(by decide), batch29[28]'(by decide), batch29[54]'(by decide),
  batch31[7]'(by decide), batch31[20]'(by decide), batch34[12]'(by decide), batch34[13]'(by decide), batch37[16]'(by decide), batch39[22]'(by decide),
  batch39[25]'(by decide), batch40[61]'(by decide), batch40[63]'(by decide), batch45[61]'(by decide), batch46[55]'(by decide), batch46[56]'(by decide),
  batch47[29]'(by decide), batch47[35]'(by decide), batch48[9]'(by decide), batch48[19]'(by decide), batch48[23]'(by decide), batch56[60]'(by decide),
  batch75[63]'(by decide), batch97[60]'(by decide)
]
  ears := #[]
  accepted := localKeys214.contains
  exactCore := true

private def localIndex214 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17910149431831, 3, [5, 6, 7, 9], 25⟩, ⟨17918743036439, 3, [0, 3, 7, 9], 21⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨22299672592919, 2, [0, 2, 6, 7, 8], 14⟩, ⟨26699799478807, 3, [0, 4, 8], 17⟩,
  ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17901572080151, 3, [0, 5, 6, 9], 17⟩, ⟨17903715369495, 3, [0, 4, 5, 9], 33⟩, ⟨17903777759767, 3, [0, 6, 9], 24⟩, ⟨17905858396695, 2, [3, 5, 7, 8, 9], 21⟩, ⟨17905862853143, 3, [0, 3, 5, 9], 33⟩,
  ⟨17905866523159, 3, [0, 3, 8, 9], 35⟩, ⟨17910169879063, 3, [0, 6, 9], 21⟩, ⟨17910174073367, 3, [0, 4, 8, 9], 34⟩, ⟨17910220210711, 3, [0, 3, 4, 6], 30⟩, ⟨17927329038871, 3, [0, 1, 5, 7], 25⟩, ⟨18451319243287, 3, [0, 6, 8], 19⟩,
  ⟨18451319505431, 2, [0, 2, 5, 6, 8], 18⟩, ⟨18451323437591, 3, [0, 4, 9], 20⟩, ⟨18451327369751, 3, [0, 6, 9], 19⟩, ⟨18451352535575, 3, [5, 6, 8], 20⟩, ⟨18453466464791, 3, [0, 6, 8], 28⟩, ⟨18459908915735, 2, [0, 2, 6, 8, 9], 18⟩,
  ⟨19001079513623, 3, [0, 5, 8, 9], 27⟩, ⟨19001091572247, 3, [0, 6, 8], 24⟩, ⟨20100590879255, 2, [0, 1, 4, 6], 16⟩, ⟨20100594811415, 3, [0, 6, 8, 9], 29⟩, ⟨22299626455575, 2, [0, 2, 3, 4, 8], 15⟩, ⟨26697656451607, 3, [0, 4, 5, 8], 20⟩,
  ⟨26697664578071, 3, [0, 6, 8], 15⟩, ⟨31095702700567, 3, [0, 3, 8], 17⟩, ⟨31095732060695, 3, [0, 7, 8], 19⟩, ⟨17901572342295, 3, [0, 5, 8, 9], 31⟩, ⟨17901588595223, 3, [0, 4, 8, 9], 33⟩, ⟨17901588857367, 2, [0, 5, 6, 8, 9], 26⟩,
  ⟨17901605634583, 3, [0, 5, 8, 9], 23⟩, ⟨17901621887511, 3, [0, 6, 8, 9], 33⟩, ⟨17901639189015, 2, [0, 5, 6, 8, 9], 24⟩, ⟨17901655441943, 3, [0, 6, 8, 9], 35⟩, ⟨17901672219159, 3, [0, 6, 8, 9], 30⟩, ⟨17903735816727, 3, [0, 3, 4, 8], 20⟩,
  ⟨19001146098199, 3, [0, 6, 8, 9], 28⟩, ⟨26697698132503, 3, [0, 6, 8], 19⟩
]

private theorem localIndexSound214 : checkSeedIndex localPlan214 localIndex214 = true :=
  index_of_summary_map localPlan214 (by decide +kernel)

private def localTags214 : Array Nat :=
  #[
  3927078284404074068174510350563953649944489787382759442, 4501768496800599021576623924317790667841423286471426090, 4022860717232131899340704914785389102365392624790736926, 392893612981028156949667812967222144786715507869828972587,
  3831295851486814617344306063084734625468410780862840875, 4118643150061577763392805908944279692928748130788835369, 3927078284404074089281520653270735839827044879835660335, 4501768496800599021576621943613727811225946573454901290,
  3256601254607680160244422820764884937379253899219374085, 392516436037296924480450236300052209019359473357686308903, 4022860717232131899340382847367440085295868249400676367, 396437508919280524934621490467537457919324207922325422123,
  4118643150060188369397556852765570698265131370614292523, 4124576846841557327299325760053968475909240716855214127, 3927078284404074068174510355492819332807014287992553519, 4501768496800599021576621943613727811225946573454901290,
  4022860717232131899340704914786598028185288728942153733, 392893612981028156949667812967222144786715507865534005291, 3065036388862362878403792874819066400419097337830244395, 394719408607490891597683756959973251033382673357459292193,
  396060320282911764445754328481541905669556211104486658068, 394623598315076392801077824760092986801747826890201632805, 395677234396604069911730335063607099986631062077388754962, 4022860717232131899340382847367440085295850725666455571,
  395096575321022872183557936739550357017754244334226440235, 4118643150060188369397556852765570642924617665918992427, 4124576846841557327299325760052759550089626087680507951, 3927078284404074068174510355490401481167222075394752559,
  4501768496800599021571429646755192983597416077125681194, 4022860717232131899340704914784180158098470971953057797, 392893612981028156949667812887993982272451170271990054955, 3160818821779622329021435771564933397400951092235141163,
  394815192410876756786997688222771252504286724681862938658, 3262542349818765021458476734136617106272338861481394217, 3933044224695590979239555015536874341723493870456012839, 3070992098866814617348182631769679569911838653050191914,
  395096575321024253389716099433313823904656091456848658465, 392612219931247505932247010616931921656739744430412075034, 394815158796339098176111146710273798994321071179842388002, 393282658961756019040036882389253442748611095086766882857,
  17734190632960
]

private theorem localCoverage214 :
    indexedCliqueCoverage localPlan214 localIndex214 17901571555863 34976332268055 localTags214 = true := by decide +kernel

theorem localCovered214 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901571555863 x) (upper : packedSubset x 34976332268055)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan214 localIndex214 localIndexSound214
    localCoverage214 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows214 kept (equal rfl ▸ correct) noClique

private def localKeys215 : List Nat := [17901571564055]

private def localRows215 : List LiftReceipt := [liftRows106[17]'(by decide)]

private theorem alignedRows215 :
    localRows215.map (fun row => row.record.core) = localKeys215 := by rfl

private def localPlan215 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[30]'(by decide), batch0[51]'(by decide), batch0[61]'(by decide), batch6[31]'(by decide), batch16[23]'(by decide), batch18[21]'(by decide),
  batch20[8]'(by decide), batch28[10]'(by decide), batch34[9]'(by decide), batch36[63]'(by decide), batch39[25]'(by decide), batch45[54]'(by decide),
  batch46[53]'(by decide), batch48[8]'(by decide), batch75[40]'(by decide)
]
  ears := #[]
  accepted := localKeys215.contains
  exactCore := true

private def localIndex215 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901592535575, 2, [0, 1, 3, 4, 6], 23⟩, ⟨17905853948439, 3, [0, 1, 4, 7], 22⟩, ⟨17918743036439, 3, [0, 3, 7, 9], 21⟩, ⟨17901567894039, 2, [0, 1, 3, 4, 5], 26⟩, ⟨17903710659095, 3, [0, 4, 9], 24⟩, ⟨17905866523159, 3, [0, 3, 8, 9], 35⟩,
  ⟨17910153110039, 3, [0, 4, 6], 26⟩, ⟨18451318989335, 2, [0, 2, 4, 6, 8], 18⟩, ⟨20100590625303, 3, [0, 6, 8, 9], 20⟩, ⟨22299609686551, 3, [0, 7, 8], 16⟩, ⟨26697664578071, 3, [0, 6, 8], 15⟩, ⟨17901571826199, 3, [0, 4, 8, 9], 37⟩,
  ⟨17901588341271, 3, [0, 6, 8, 9], 26⟩, ⟨17901638672919, 3, [0, 4, 6, 8], 21⟩, ⟨19001074803223, 2, [0, 2, 4, 6, 8], 18⟩
]

private theorem localIndexSound215 : checkSeedIndex localPlan215 localIndex215 = true :=
  index_of_summary_map localPlan215 (by decide +kernel)

private def localTags215 : Array Nat :=
  #[
  3927078284404074068174510350563953649944489787382759442, 392707970210571215966398883979706994852404997770208542762, 6002478636670488293370778953625423020102349553139743
]

private theorem localCoverage215 :
    indexedCliqueCoverage localPlan215 localIndex215 17901571564055 34976332276247 localTags215 = true := by decide +kernel

theorem localCovered215 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901571564055 x) (upper : packedSubset x 34976332276247)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan215 localIndex215 localIndexSound215
    localCoverage215 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows215 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8

namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys216 : List Nat := [17901571555895, 17901571564087, 17901571818039, 17901605110327, 17901605372471, 17903719039543, 17903719301687, 17903752593975, 17903752856119, 17910161490487, 17910161752631, 17910195044919, 17910195307063, 17912308974135, 17912309236279, 17912342528567, 17912342790711, 19001083183671, 19001083445815, 19001116738103, 19001117000247, 19003230667319, 19003230929463, 19003264221751, 19003264483895, 19009673118263, 19009673380407, 19009706672695, 19009706934839, 19011820601911, 19011820864055, 19011854156343, 19011854418487, 22299618066999, 22299618329143, 22299651621431, 22299651883575, 22301765550647, 22301765812791, 22301799105079, 22301799367223, 22308208001591, 22308208263735, 22308241556023, 22308241818167, 22310355485239, 22310355747383, 22310389039671, 22310389301815, 23399129694775, 23399129956919, 23399163249207, 23399163511351, 23401277178423, 23401277440567, 23401310732855, 23401310994999, 23407719629367, 23407719891511, 23407753183799, 23407753445943, 23409867113015, 23409867375159, 23409900667447, 23409900929591]

private def localRows216 : List LiftReceipt := [liftRows106[18]'(by decide), liftRows108[18]'(by decide), liftRows107[18]'(by decide), liftRows107[2]'(by decide), liftRows108[2]'(by decide), liftRows106[26]'(by decide), liftRows107[26]'(by decide), liftRows107[10]'(by decide), liftRows108[10]'(by decide), liftRows106[22]'(by decide), liftRows107[22]'(by decide), liftRows107[6]'(by decide), liftRows108[6]'(by decide), liftRows106[30]'(by decide), liftRows107[30]'(by decide), liftRows107[14]'(by decide), liftRows108[14]'(by decide), liftRows106[20]'(by decide), liftRows107[20]'(by decide), liftRows107[4]'(by decide), liftRows108[4]'(by decide), liftRows106[28]'(by decide), liftRows107[28]'(by decide), liftRows107[12]'(by decide), liftRows108[12]'(by decide), liftRows106[24]'(by decide), liftRows107[24]'(by decide), liftRows107[8]'(by decide), liftRows108[8]'(by decide), liftRows107[0]'(by decide), liftRows108[0]'(by decide), liftRows107[16]'(by decide), liftRows108[16]'(by decide), liftRows106[19]'(by decide), liftRows107[19]'(by decide), liftRows107[3]'(by decide), liftRows108[3]'(by decide), liftRows106[27]'(by decide), liftRows107[27]'(by decide), liftRows107[11]'(by decide), liftRows108[11]'(by decide), liftRows106[23]'(by decide), liftRows107[23]'(by decide), liftRows107[7]'(by decide), liftRows108[7]'(by decide), liftRows106[31]'(by decide), liftRows107[31]'(by decide), liftRows107[15]'(by decide), liftRows108[15]'(by decide), liftRows106[21]'(by decide), liftRows107[21]'(by decide), liftRows107[5]'(by decide), liftRows108[5]'(by decide), liftRows106[29]'(by decide), liftRows107[29]'(by decide), liftRows107[13]'(by decide), liftRows108[13]'(by decide), liftRows106[25]'(by decide), liftRows107[25]'(by decide), liftRows107[9]'(by decide), liftRows108[9]'(by decide), liftRows107[1]'(by decide), liftRows108[1]'(by decide), liftRows107[17]'(by decide), liftRows108[17]'(by decide)]

private theorem alignedRows216 :
    localRows216.map (fun row => row.record.core) = localKeys216 := by rfl

private def localPlan216 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[30]'(by decide), batch0[34]'(by decide), batch0[54]'(by decide), batch0[61]'(by decide), batch1[0]'(by decide), batch1[31]'(by decide),
  batch1[33]'(by decide), batch5[28]'(by decide), batch6[31]'(by decide), batch9[24]'(by decide), batch9[32]'(by decide), batch16[23]'(by decide),
  batch16[40]'(by decide), batch17[56]'(by decide), batch18[20]'(by decide), batch18[21]'(by decide), batch20[8]'(by decide), batch22[30]'(by decide),
  batch28[5]'(by decide), batch33[57]'(by decide), batch34[12]'(by decide), batch34[13]'(by decide), batch39[14]'(by decide), batch39[22]'(by decide),
  batch40[59]'(by decide), batch43[31]'(by decide), batch43[50]'(by decide), batch46[24]'(by decide), batch46[29]'(by decide), batch46[32]'(by decide),
  batch47[13]'(by decide), batch62[43]'(by decide), batch63[50]'(by decide), batch75[38]'(by decide), batch97[28]'(by decide), batch97[60]'(by decide)
]
  ears := #[]
  accepted := localKeys216.contains
  exactCore := true

private def localIndex216 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901592535575, 2, [0, 1, 3, 4, 6], 23⟩, ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17910149431831, 3, [5, 6, 7, 9], 25⟩, ⟨17918743036439, 3, [0, 3, 7, 9], 21⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨26699799478807, 3, [0, 4, 8], 17⟩,
  ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17901563691575, 3, [0, 5, 6, 9], 21⟩, ⟨17901567894039, 2, [0, 1, 3, 4, 5], 26⟩, ⟨17901626606135, 2, [0, 3, 4, 5, 6], 23⟩, ⟨17901630276151, 3, [0, 6, 8, 9], 30⟩, ⟨17903710659095, 3, [0, 4, 9], 24⟩,
  ⟨17903715369495, 3, [0, 4, 5, 9], 33⟩, ⟨17905854202423, 3, [0, 5, 7, 9], 39⟩, ⟨17905862853143, 3, [0, 3, 5, 9], 33⟩, ⟨17905866523159, 3, [0, 3, 8, 9], 35⟩, ⟨17910153110039, 3, [0, 4, 6], 26⟩, ⟨17927329038871, 3, [0, 1, 5, 7], 25⟩,
  ⟨18451318981175, 2, [0, 2, 6, 8, 9], 18⟩, ⟨20100586422839, 3, [6, 8, 9], 20⟩, ⟨20100590879255, 2, [0, 1, 4, 6], 16⟩, ⟨20100594811415, 3, [0, 6, 8, 9], 29⟩, ⟨26697656189495, 3, [6, 8, 9], 17⟩, ⟨26697656451607, 3, [0, 4, 5, 8], 20⟩,
  ⟨31095698506295, 3, [0, 1, 7, 8], 22⟩, ⟨17901563437623, 3, [0, 4, 8, 9], 41⟩, ⟨17901563953719, 3, [0, 5, 8, 9], 39⟩, ⟨17901579952695, 3, [0, 6, 8, 9], 30⟩, ⟨17901580206647, 3, [4, 8, 9], 28⟩, ⟨17901580468791, 2, [0, 5, 6, 8, 9], 26⟩,
  ⟨17901597246007, 3, [0, 5, 8, 9], 27⟩, ⟨17918747492887, 3, [0, 5, 7, 9], 23⟩, ⟨17920894714391, 3, [0, 7, 8, 9], 31⟩, ⟨19001074803239, 3, [1, 4, 6, 8], 21⟩, ⟨22299609686567, 3, [0, 4, 8], 26⟩, ⟨26697698132503, 3, [0, 6, 8], 19⟩
]

private theorem localIndexSound216 : checkSeedIndex localPlan216 localIndex216 = true :=
  index_of_summary_map localPlan216 (by decide +kernel)

private def localTags216 : Array Nat :=
  #[
  3831295851486814617343983044943342565509482891107762189, 4118643150061575041222139588031664369211556367302262825, 3927078284404074089286712791663274545964632408742821935, 4501768496800599021535083647973611704462321671341801514,
  3735507572652208844880798984313119601487903300264857606, 4022860808109050810394605657525777630972200531582844968, 3831295851488198226643162930040001993215545529498271787, 4118643150061575041139062838295106813560419172972363817,
  2969248201038488973956448639745489377455510052336435247, 4501768587698438471296750624203100536036324036917133344, 394048930116258375582339395172891870039824706073869357078, 392893612981029538496108342502723717916578761400477945859,
  392707995056388961619398580947786270136208191069589409811, 4124575385339919996396407551433016689014859440775499791, 394144718304239743756982474161120037620809628516479402031, 4501768587341626548120260653938529043673950253087985682,
  394048933038860236830571679096063292315253673381923590150, 392516416946229688022453237344020112710186983904504647684, 3160818821779622307883271846162133644072900906527232014, 394144715381236469095109137894589419429072675250075271202,
  3262543811298099225155142086959460765762066639588294697, 3933033994184129662919127589743045327742356278928212007, 3070996483683935341388185284103616664305224048785948714, 394521889493199545067831719298132457960799064286029807649,
  395294081281600154852678529212076847499866588374303838227, 394144691997210271800579369885895538726487872813887062050, 393570022336602090811131603290234860095163645818598719529, 4501768496800599000376152045404177440928872420400041985,
  4501768587720739216495281247344711425939490725660659734, 392893612981028156949667489473722733201665146167145730071, 392893612981029538496108342502723717917725789381026840619, 4118643150060188369397556847851211905024925980253360148,
  4124601692369391952648935222686453559758307087374286895, 4501768496800599000376152045404252464986018597289001007, 4501768587341626548120260653938604233746427579164463110, 2394559359065967588112614927715677470837545581128454150,
  394426108521894045808025836500873042384139109026722938906, 393091132094696457035552864927630689289686344392248594466, 4121
]

private theorem localCoverage216 :
    indexedCliqueCoverage localPlan216 localIndex216 17901571555895 34976332276279 localTags216 = true := by decide +kernel

theorem localCovered216 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901571555895 x) (upper : packedSubset x 34976332276279)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan216 localIndex216 localIndexSound216
    localCoverage216 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows216 kept (equal rfl ▸ correct) noClique

private def localKeys217 : List Nat := [17901571555855, 17901571555871, 17901588333071]

private def localRows217 : List LiftReceipt := [liftRows108[19]'(by decide), liftRows108[21]'(by decide), liftRows108[20]'(by decide)]

private theorem alignedRows217 :
    localRows217.map (fun row => row.record.core) = localKeys217 := by rfl

private def localPlan217 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[52]'(by decide), batch0[55]'(by decide), batch0[60]'(by decide), batch1[11]'(by decide), batch1[20]'(by decide), batch1[23]'(by decide),
  batch4[28]'(by decide), batch4[29]'(by decide), batch5[13]'(by decide), batch5[26]'(by decide), batch6[34]'(by decide), batch6[43]'(by decide),
  batch6[45]'(by decide), batch6[46]'(by decide), batch7[31]'(by decide), batch8[32]'(by decide), batch8[49]'(by decide), batch9[30]'(by decide),
  batch9[53]'(by decide), batch9[61]'(by decide), batch16[11]'(by decide), batch16[41]'(by decide), batch20[19]'(by decide), batch30[51]'(by decide),
  batch31[8]'(by decide), batch39[13]'(by decide), batch39[24]'(by decide), batch60[26]'(by decide)
]
  ears := #[]
  accepted := localKeys217.contains
  exactCore := true

private def localIndex217 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17905858134543, 3, [3, 8, 9], 24⟩, ⟨17910153101839, 3, [2, 6, 9], 20⟩, ⟨17918743036431, 3, [8, 9], 22⟩, ⟨18451318981135, 3, [1, 4, 8], 24⟩, ⟨20100586422799, 3, [6, 8, 9], 21⟩, ⟨22299609678351, 3, [2, 3, 8], 24⟩,
  ⟨17901563175455, 3, [1, 3, 4, 8], 31⟩, ⟨17901563175471, 2, [0, 1, 3, 4, 8], 28⟩, ⟨17901563429407, 3, [4, 8, 9], 32⟩, ⟨17901563691551, 2, [1, 5, 8, 9], 26⟩, ⟨17901571555887, 3, [1, 6, 8, 9], 28⟩, ⟨17901571564047, 2, [0, 1, 3, 4, 8], 28⟩,
  ⟨17901571817999, 3, [4, 8, 9], 28⟩, ⟨17901572080143, 2, [1, 5, 6, 8, 9], 26⟩, ⟨17901579944479, 3, [1, 6, 8], 15⟩, ⟨17901596721695, 3, [6, 8, 9], 32⟩, ⟨17901605110287, 3, [1, 6, 8, 9], 31⟩, ⟨17901630276127, 3, [6, 8, 9], 30⟩,
  ⟨17901638664719, 3, [0, 1, 3, 8], 17⟩, ⟨17901647053327, 3, [6, 8, 9], 26⟩, ⟨17903710650911, 3, [1, 4, 8], 26⟩, ⟨17903719039503, 3, [1, 8, 9], 30⟩, ⟨17910165684767, 3, [0, 1, 6], 23⟩, ⟨19001074795039, 2, [1, 2, 6, 8], 17⟩,
  ⟨19001083183631, 3, [6, 8, 9], 24⟩, ⟨26697656189471, 3, [1, 6, 8], 17⟩, ⟨26697664578063, 3, [1, 6, 8], 17⟩, ⟨17910161490447, 3, [6, 8, 9], 30⟩
]

private theorem localIndexSound217 : checkSeedIndex localPlan217 localIndex217 = true :=
  index_of_summary_map localPlan217 (by decide +kernel)

private def localTags217 : Array Nat :=
  #[
  3256601254607680139049144342970379946981235082668605444, 392516411191367668615037828419223635026595677891209986087, 392612222854070984578954190912677387477878371878552211457, 3735507572652208823695905100241804546696248371275567106,
  394910934012000673781792828822534604755020722857713401896, 1245160025963076100968297355226564390530797353569685504, 3927078284404074068174510350563953649944489787382759442, 394240464290403783143002687414759208944270036497777492010,
  4022860717232131899340382847367440085295850725934305297, 393953150605922062285400679133414169631337598417552408619, 1163299504624983674895
]

private theorem localCoverage217 :
    indexedCliqueCoverage localPlan217 localIndex217 17901571555855 34976332276287 localTags217 = true := by decide +kernel

theorem localCovered217 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901571555855 x) (upper : packedSubset x 34976332276287)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan217 localIndex217 localIndexSound217
    localCoverage217 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows217 kept (equal rfl ▸ correct) noClique

private def localKeys218 : List Nat := [17901571556119, 17901571556151, 17901588333335, 17901605110551, 17901605110583, 19001083183895, 19001116738327]

private def localRows218 : List LiftReceipt := [liftRows108[22]'(by decide), liftRows108[27]'(by decide), liftRows108[26]'(by decide), liftRows108[24]'(by decide), liftRows108[28]'(by decide), liftRows108[23]'(by decide), liftRows108[25]'(by decide)]

private theorem alignedRows218 :
    localRows218.map (fun row => row.record.core) = localKeys218 := by rfl

private def localPlan218 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[34]'(by decide), batch0[54]'(by decide), batch0[61]'(by decide), batch1[0]'(by decide), batch4[34]'(by decide), batch5[28]'(by decide),
  batch6[38]'(by decide), batch7[26]'(by decide), batch8[51]'(by decide), batch9[24]'(by decide), batch9[32]'(by decide), batch9[55]'(by decide),
  batch15[20]'(by decide), batch16[4]'(by decide), batch16[18]'(by decide), batch17[56]'(by decide), batch17[58]'(by decide), batch18[2]'(by decide),
  batch18[7]'(by decide), batch20[22]'(by decide), batch28[5]'(by decide), batch28[7]'(by decide), batch31[12]'(by decide), batch33[57]'(by decide),
  batch33[59]'(by decide), batch34[5]'(by decide), batch36[61]'(by decide), batch39[14]'(by decide), batch39[16]'(by decide), batch42[34]'(by decide),
  batch43[29]'(by decide), batch43[51]'(by decide), batch45[53]'(by decide), batch45[58]'(by decide), batch46[21]'(by decide), batch46[55]'(by decide),
  batch47[13]'(by decide), batch48[5]'(by decide), batch48[7]'(by decide), batch60[12]'(by decide), batch60[16]'(by decide), batch60[28]'(by decide),
  batch62[36]'(by decide), batch75[33]'(by decide), batch75[48]'(by decide), batch87[59]'(by decide), batch90[24]'(by decide), batch97[59]'(by decide),
  batch97[60]'(by decide)
]
  ears := #[]
  accepted := localKeys218.contains
  exactCore := true

private def localIndex218 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17910149431831, 3, [5, 6, 7, 9], 25⟩, ⟨17918743036439, 3, [0, 3, 7, 9], 21⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨17901563175703, 2, [0, 3, 4, 8, 9], 28⟩, ⟨17901563691575, 3, [0, 5, 6, 9], 21⟩,
  ⟨17901571556111, 3, [1, 5, 6, 8], 31⟩, ⟨17901576274711, 3, [0, 5, 8, 9], 30⟩, ⟨17901609304855, 3, [0, 6, 8, 9], 28⟩, ⟨17901626606135, 2, [0, 3, 4, 5, 6], 23⟩, ⟨17901630276151, 3, [0, 6, 8, 9], 30⟩, ⟨17901642859287, 3, [0, 6, 8, 9], 30⟩,
  ⟨17903706456887, 3, [0, 3, 4, 9], 29⟩, ⟨17903706981143, 3, [0, 5, 7, 9], 25⟩, ⟨17903710651159, 3, [0, 6, 7, 9], 33⟩, ⟨17905854202423, 3, [0, 5, 7, 9], 39⟩, ⟨17905854202647, 3, [0, 5, 7, 9], 37⟩, ⟨17905854464791, 3, [0, 3, 5, 9], 27⟩,
  ⟨17905858134807, 3, [0, 3, 5, 9], 41⟩, ⟨17910165685015, 2, [0, 1, 4, 6, 9], 20⟩, ⟨18451318981175, 2, [0, 2, 6, 8, 9], 18⟩, ⟨18451318981399, 3, [0, 8, 9], 28⟩, ⟨19001087378199, 2, [0, 2, 6, 8, 9], 17⟩, ⟨20100586422839, 3, [6, 8, 9], 20⟩,
  ⟨20100586423063, 3, [0, 3, 8], 17⟩, ⟨20100590617367, 3, [6, 8, 9], 21⟩, ⟨22299609678615, 3, [0, 3, 9], 23⟩, ⟨26697656189495, 3, [6, 8, 9], 17⟩, ⟨26697656189719, 3, [0, 6, 8], 15⟩, ⟨17901559759671, 2, [0, 1, 3, 5, 9], 27⟩,
  ⟨17901563429687, 3, [0, 5, 8, 9], 24⟩, ⟨17901563953943, 3, [0, 3, 5, 9], 39⟩, ⟨17901571818263, 3, [0, 5, 8, 9], 20⟩, ⟨17901572080407, 3, [0, 5, 6, 9], 21⟩, ⟨17901579944759, 3, [6, 8, 9], 28⟩, ⟨17901588595223, 3, [0, 4, 8, 9], 33⟩,
  ⟨17901597246007, 3, [0, 5, 8, 9], 27⟩, ⟨17901634994967, 2, [0, 5, 6, 8, 9], 24⟩, ⟨17901638664983, 3, [0, 6, 8, 9], 35⟩, ⟨17910153102135, 3, [0, 3, 8, 9], 28⟩, ⟨17910153364247, 3, [0, 6, 7, 9], 40⟩, ⟨17910161490711, 3, [0, 3, 8, 9], 22⟩,
  ⟨17918747230999, 3, [0, 7, 8, 9], 37⟩, ⟨19001074795319, 3, [0, 3, 8, 9], 19⟩, ⟨19001104155447, 3, [0, 3, 5, 8], 27⟩, ⟨27797172011799, 3, [3, 6, 8, 9], 26⟩, ⟨17901605634839, 2, [0, 3, 5, 8, 9], 26⟩, ⟨26697672966935, 3, [0, 6, 9], 19⟩,
  ⟨26697698132503, 3, [0, 6, 8], 19⟩
]

private theorem localIndexSound218 : checkSeedIndex localPlan218 localIndex218 = true :=
  index_of_summary_map localPlan218 (by decide +kernel)

private def localTags218 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 3933041302139718552634715337429912698460626646294724641, 395964542234700137305517024524927746384401204355382575146, 396916413775801115202858150419992294807519560100271292442,
  396251867610659740286826534303865125672653700528730607642, 3927078284404074068174510350563953649944507439966457874, 393665804769430140815876051225023398359975112792135630890, 393570022336222982545299895563213544275172454298173313035,
  395383899235190930187900967226342619873817007535181140005, 395383906542721417927901648481847414077942577015013511170, 1819864762099019842267275141272561245417569658714918933, 4118643150060188369397556847851211903877053527262560280,
  2496306271242811300906243047337315193629610258114215983, 394815189487873482103991703266631283946043596832973520927, 2490341791984625939665283817900239247108361378675298327, 392995364277107782347414394193736403676585889894483623967,
  395192334369534815907816084812926576028876964515234185235, 324998879305466714601631750295567
]

private theorem localCoverage218 :
    indexedCliqueCoverage localPlan218 localIndex218 17901571556103 34976332276543 localTags218 = true := by decide +kernel

theorem localCovered218 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901571556103 x) (upper : packedSubset x 34976332276543)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan218 localIndex218 localIndexSound218
    localCoverage218 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows218 kept (equal rfl ▸ correct) noClique

private def localKeys219 : List Nat := [17901571555991, 17901605110423]

private def localRows219 : List LiftReceipt := [liftRows108[29]'(by decide), liftRows108[30]'(by decide)]

private theorem alignedRows219 :
    localRows219.map (fun row => row.record.core) = localKeys219 := by rfl

private def localPlan219 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[54]'(by decide), batch0[61]'(by decide), batch1[0]'(by decide), batch1[46]'(by decide), batch1[50]'(by decide), batch2[58]'(by decide),
  batch2[60]'(by decide), batch3[61]'(by decide), batch5[16]'(by decide), batch6[37]'(by decide), batch6[47]'(by decide), batch6[48]'(by decide),
  batch6[50]'(by decide), batch7[25]'(by decide), batch7[49]'(by decide), batch8[60]'(by decide), batch15[17]'(by decide), batch15[22]'(by decide),
  batch16[16]'(by decide), batch18[7]'(by decide), batch18[16]'(by decide), batch19[28]'(by decide), batch20[40]'(by decide), batch27[28]'(by decide),
  batch27[30]'(by decide), batch28[2]'(by decide), batch28[6]'(by decide), batch28[17]'(by decide), batch31[2]'(by decide), batch34[4]'(by decide),
  batch36[60]'(by decide), batch39[25]'(by decide), batch40[61]'(by decide), batch43[40]'(by decide), batch45[32]'(by decide), batch45[38]'(by decide),
  batch47[13]'(by decide), batch47[14]'(by decide), batch47[51]'(by decide), batch48[6]'(by decide), batch48[9]'(by decide), batch48[21]'(by decide),
  batch60[13]'(by decide), batch60[27]'(by decide), batch81[62]'(by decide), batch86[9]'(by decide), batch89[63]'(by decide)
]
  ears := #[]
  accepted := localKeys219.contains
  exactCore := true

private def localIndex219 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17910149431831, 3, [5, 6, 7, 9], 25⟩, ⟨17918743036439, 3, [0, 3, 7, 9], 21⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨17901558981303, 2, [0, 3, 4, 5, 6], 28⟩, ⟨17901558981527, 2, [0, 3, 4, 5, 6], 28⟩, ⟨17901559235255, 2, [0, 1, 3, 5, 9], 27⟩,
  ⟨17901559235479, 3, [0, 3, 5, 9], 35⟩, ⟨17901563167415, 3, [0, 3, 8, 9], 19⟩, ⟨17901563429527, 3, [3, 5, 7, 8], 35⟩, ⟨17901571555983, 3, [1, 6, 8, 9], 35⟩, ⟨17901572080151, 3, [0, 5, 6, 9], 17⟩, ⟨17901575750327, 2, [0, 3, 4, 5, 8], 25⟩,
  ⟨17901575750551, 3, [0, 3, 8, 9], 35⟩, ⟨17901576274583, 2, [0, 1, 3, 5, 6], 25⟩, ⟨17901584138903, 3, [0, 1, 3, 6], 26⟩, ⟨17901626081975, 2, [0, 3, 4, 5, 6], 23⟩, ⟨17903706456759, 2, [0, 3, 4, 5, 9], 22⟩, ⟨17903706456983, 3, [0, 3, 7, 9], 35⟩,
  ⟨17903710651031, 3, [0, 3, 5, 9], 33⟩, ⟨17905858134807, 3, [0, 3, 5, 9], 41⟩, ⟨17905862328983, 3, [0, 3, 5, 9], 35⟩, ⟨17910148907703, 3, [0, 1, 3, 9], 29⟩, ⟨17910220210711, 3, [0, 3, 4, 6], 30⟩, ⟨18451314786999, 3, [1, 3, 8], 23⟩,
  ⟨18451314787223, 3, [1, 3, 8], 21⟩, ⟨18451315311255, 2, [0, 2, 3, 4, 5], 18⟩, ⟨18451318981271, 3, [0, 6, 8], 19⟩, ⟨18451323175575, 3, [0, 8, 9], 26⟩, ⟨19001078989463, 3, [0, 3, 5, 8], 24⟩, ⟨20100590617239, 3, [0, 6, 8, 9], 20⟩,
  ⟨22299609678487, 3, [0, 3, 8], 15⟩, ⟨26697664578071, 3, [0, 6, 8], 15⟩, ⟨31095702700567, 3, [0, 3, 8], 17⟩, ⟨17901563691703, 3, [0, 3, 5, 9], 25⟩, ⟨17901571556247, 3, [0, 3, 8, 9], 19⟩, ⟨17901571564183, 3, [0, 3, 4, 8], 39⟩,
  ⟨17901597246007, 3, [0, 5, 8, 9], 27⟩, ⟨17901597246103, 3, [0, 3, 5, 6], 27⟩, ⟨17901630276503, 3, [0, 3, 5, 6], 31⟩, ⟨17901638664855, 3, [0, 3, 6, 8], 21⟩, ⟨17901639189015, 2, [0, 5, 6, 8, 9], 24⟩, ⟨17901663830679, 3, [3, 5, 6, 8], 26⟩,
  ⟨17910153102231, 3, [0, 3, 9], 23⟩, ⟨17910161490583, 3, [0, 3, 8, 9], 36⟩, ⟨22299647427223, 3, [0, 3, 5, 8], 32⟩, ⟨26697689744023, 3, [3, 5, 6, 8], 16⟩, ⟨17901572080535, 3, [0, 3, 5, 9], 25⟩
]

private theorem localIndexSound219 : checkSeedIndex localPlan219 localIndex219 = true :=
  index_of_summary_map localPlan219 (by decide +kernel)

private def localTags219 : Array Nat :=
  #[
  2969248110027757063383897408405693854028420031537414152, 395192350537396686005814621466608869499292464252153036832, 396054364572795818168249400424512028748788793122274218016, 4022860717232131899340382847367440085295868288055906326,
  396251890994663642961027490673931825675512615433277472811, 393276728097167901922360527743545972724455587760301412366, 395677190551666454072232511478700325468278260916320735261, 392989382260118466586716731251924980880693048730606239757,
  3735507572652208823695905105181475445641341794340900887, 2394559450232806735381686129058179284775715773417455656, 478972085685111512727147436349803764932236489256927258, 395575468485329654035196441860241127628049670999291068429,
  396724821141257075629063002817438481543712050629379690520, 325231701492901841092781168463910
]

private theorem localCoverage219 :
    indexedCliqueCoverage localPlan219 localIndex219 17901571555975 34976332276671 localTags219 = true := by decide +kernel

theorem localCovered219 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901571555975 x) (upper : packedSubset x 34976332276671)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan219 localIndex219 localIndexSound219
    localCoverage219 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows219 kept (equal rfl ▸ correct) noClique

private def localKeys220 : List Nat := [17901605110615]

private def localRows220 : List LiftReceipt := [liftRows108[31]'(by decide)]

private theorem alignedRows220 :
    localRows220.map (fun row => row.record.core) = localKeys220 := by rfl

private def localPlan220 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[61]'(by decide), batch1[0]'(by decide), batch1[46]'(by decide), batch1[47]'(by decide), batch2[58]'(by decide), batch2[59]'(by decide),
  batch3[58]'(by decide), batch3[63]'(by decide), batch4[31]'(by decide), batch5[30]'(by decide), batch6[35]'(by decide), batch6[36]'(by decide),
  batch6[37]'(by decide), batch6[48]'(by decide), batch6[49]'(by decide), batch8[60]'(by decide), batch8[61]'(by decide), batch15[17]'(by decide),
  batch15[18]'(by decide), batch15[20]'(by decide), batch16[14]'(by decide), batch18[6]'(by decide), batch18[7]'(by decide), batch18[16]'(by decide),
  batch18[21]'(by decide), batch19[28]'(by decide), batch19[29]'(by decide), batch20[4]'(by decide), batch21[23]'(by decide), batch21[24]'(by decide),
  batch27[28]'(by decide), batch27[29]'(by decide), batch30[54]'(by decide), batch33[57]'(by decide), batch33[58]'(by decide), batch36[59]'(by decide),
  batch38[55]'(by decide), batch45[31]'(by decide), batch46[21]'(by decide), batch90[13]'(by decide), batch90[14]'(by decide)
]
  ears := #[]
  accepted := localKeys220.contains
  exactCore := true

private def localIndex220 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17918743036439, 3, [0, 3, 7, 9], 21⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨17901558981303, 2, [0, 3, 4, 5, 6], 28⟩, ⟨17901558981335, 3, [1, 4, 9], 33⟩, ⟨17901559235255, 2, [0, 1, 3, 5, 9], 27⟩, ⟨17901559235159, 3, [0, 3, 5, 9], 44⟩,
  ⟨17901563167351, 3, [0, 3, 8, 9], 19⟩, ⟨17901563167447, 3, [0, 3, 5, 6], 19⟩, ⟨17901563175511, 2, [4, 6, 8, 9], 28⟩, ⟨17901563691607, 3, [0, 1, 3, 5], 31⟩, ⟨17901571555919, 3, [1, 6, 8, 9], 31⟩, ⟨17901567361623, 3, [0, 3, 8, 9], 15⟩,
  ⟨17901571555983, 3, [1, 6, 8, 9], 35⟩, ⟨17901575750327, 2, [0, 3, 4, 5, 8], 25⟩, ⟨17901575750231, 3, [3, 5, 8], 26⟩, ⟨17901626081975, 2, [0, 3, 4, 5, 6], 23⟩, ⟨17901626081879, 2, [0, 1, 3, 5, 6], 23⟩, ⟨17903706456759, 2, [0, 3, 4, 5, 9], 22⟩,
  ⟨17903706456791, 2, [0, 2, 3, 7, 9], 22⟩, ⟨17903706456887, 3, [0, 3, 4, 9], 29⟩, ⟨17903710650967, 2, [0, 3, 7, 9], 22⟩, ⟨17905858134615, 3, [0, 3, 5], 23⟩, ⟨17905858134807, 3, [0, 3, 5, 9], 41⟩, ⟨17905862328983, 3, [0, 3, 5, 9], 35⟩,
  ⟨17905866523159, 3, [0, 3, 8, 9], 35⟩, ⟨17910148907703, 3, [0, 1, 3, 9], 29⟩, ⟨17910148907735, 3, [0, 2, 3, 9], 29⟩, ⟨17910153101911, 3, [0, 3, 9], 31⟩, ⟨17918738842295, 3, [0, 1, 3, 9], 25⟩, ⟨17918738842199, 3, [0, 2, 3, 9], 25⟩,
  ⟨18451314786999, 3, [1, 3, 8], 23⟩, ⟨18451314786903, 3, [2, 3, 8], 28⟩, ⟨19001074795095, 3, [0, 3, 5, 6], 30⟩, ⟨20100586422839, 3, [6, 8, 9], 20⟩, ⟨20100586422871, 2, [0, 2, 3, 8, 9], 16⟩, ⟨22299609678423, 3, [0, 3, 9], 23⟩,
  ⟨26697651995223, 2, [0, 2, 3, 8, 9], 14⟩, ⟨17901571556175, 3, [1, 6, 8, 9], 40⟩, ⟨17901579944759, 3, [6, 8, 9], 28⟩, ⟨17901588333207, 3, [0, 6, 8, 9], 40⟩, ⟨17901584138839, 2, [0, 3, 6, 8, 9], 27⟩
]

private theorem localIndexSound220 : checkSeedIndex localPlan220 localIndex220 = true :=
  index_of_summary_map localPlan220 (by decide +kernel)

private def localTags220 : Array Nat :=
  #[
  2490341791983227017628437837893518433516408450903965703, 395389885637287278040534742431553867483782272691755548703, 3735507572652208823695905105182684445248214219100262431, 394910931089621822707960556513248731549848825370883194920,
  2394559359065967566777465551437656089413281256521863189, 394240494981938166411544618810514458713055522591348817946, 392420671142287802447738879229098072470596473075772559376, 4405930526064279247695600987636177910938625991125766171,
  3735507572652208823695905100241729135252973076922302469, 394910931089621822707960556513248731549848825370883194920, 4022860717232131899340382847367440085295868279465971733, 393857369635108562327527600679564274883792948627428540459,
  3065036388862362857052744223633632371288204162592477224, 393857368173606924996770066787918416823448417095821426721, 395294101742935282133267421107924012613875243736033591322, 287354698095829253820379325946746364603431175895846913,
  3160818821779622307883271846162057882137265992555692036, 3065036388863753612323168932512742521014931150772568098, 393857366712127588070637927974397681206911328546118041633, 3065036388862362857052744223633632371286796787708923943,
  393761584279321832345945438096529768516536771996916252705, 395198320771631164079620024418727118289899072540897116186, 103858229106268099376689442592789875099040912838657
]

private theorem localCoverage220 :
    indexedCliqueCoverage localPlan220 localIndex220 17901571555911 34976332276735 localTags220 = true := by decide +kernel

theorem localCovered220 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901571555911 x) (upper : packedSubset x 34976332276735)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan220 localIndex220 localIndexSound220
    localCoverage220 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows220 kept (equal rfl ▸ correct) noClique

private def localKeys221 : List Nat := []

private def localRows221 : List LiftReceipt := []

private theorem alignedRows221 :
    localRows221.map (fun row => row.record.core) = localKeys221 := by rfl

private def localPlan221 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  
]
  ears := #[]
  accepted := localKeys221.contains
  exactCore := true

private def localIndex221 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound221 : checkSeedIndex localPlan221 localIndex221 = true :=
  index_of_summary_map localPlan221 (by decide +kernel)

private def localTags221 : Array Nat :=
  #[
  46
]

private theorem localCoverage221 :
    indexedCliqueCoverage localPlan221 localIndex221 17901571559943 34976332280359 localTags221 = true := by decide +kernel

theorem localCovered221 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901571559943 x) (upper : packedSubset x 34976332280359)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan221 localIndex221 localIndexSound221
    localCoverage221 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows221 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8

namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys222 : List Nat := [17901571559959, 17901571822103, 17901605114391, 17901605376535, 17901638668823, 17903719043607, 17903719305751, 17903752598039, 17903752860183, 17910161494551, 17910161756695, 17910195048983, 17910195311127, 17912308978199, 17912309240343, 17912342532631, 17912342794775, 19001083187735, 19001083449879, 19001116742167, 19001117004311, 19003230671383, 19003230933527, 19003264225815, 19003264487959, 19009673122327, 19009673384471, 19009706676759, 19009706938903, 19011820605975, 19011820868119, 19011854160407, 19011854422551, 22299618071063, 22299618333207, 22299651625495, 22299651887639, 22301765554711, 22301765816855, 22301799109143, 22301799371287, 22308208005655, 22308208267799, 22308241560087, 22308241822231, 22310355489303, 22310355751447, 22310389043735, 22310389305879, 23399129698839, 23399129960983, 23399163253271, 23399163515415, 23401277182487, 23401277444631, 23401310736919, 23401310999063, 23407719633431, 23407719895575, 23407753187863, 23407753450007, 23409867117079, 23409867379223, 23409900671511, 23409900933655]

private def localRows222 : List LiftReceipt := [liftRows109[0]'(by decide), liftRows110[1]'(by decide), liftRows109[17]'(by decide), liftRows110[17]'(by decide), liftRows109[16]'(by decide), liftRows109[8]'(by decide), liftRows110[9]'(by decide), liftRows109[25]'(by decide), liftRows110[25]'(by decide), liftRows109[4]'(by decide), liftRows110[5]'(by decide), liftRows109[21]'(by decide), liftRows110[21]'(by decide), liftRows109[12]'(by decide), liftRows110[13]'(by decide), liftRows109[29]'(by decide), liftRows110[29]'(by decide), liftRows109[2]'(by decide), liftRows110[3]'(by decide), liftRows109[19]'(by decide), liftRows110[19]'(by decide), liftRows109[10]'(by decide), liftRows110[11]'(by decide), liftRows109[27]'(by decide), liftRows110[27]'(by decide), liftRows109[6]'(by decide), liftRows110[7]'(by decide), liftRows109[23]'(by decide), liftRows110[23]'(by decide), liftRows109[14]'(by decide), liftRows110[15]'(by decide), liftRows109[31]'(by decide), liftRows110[31]'(by decide), liftRows109[1]'(by decide), liftRows110[2]'(by decide), liftRows109[18]'(by decide), liftRows110[18]'(by decide), liftRows109[9]'(by decide), liftRows110[10]'(by decide), liftRows109[26]'(by decide), liftRows110[26]'(by decide), liftRows109[5]'(by decide), liftRows110[6]'(by decide), liftRows109[22]'(by decide), liftRows110[22]'(by decide), liftRows109[13]'(by decide), liftRows110[14]'(by decide), liftRows109[30]'(by decide), liftRows110[30]'(by decide), liftRows109[3]'(by decide), liftRows110[4]'(by decide), liftRows109[20]'(by decide), liftRows110[20]'(by decide), liftRows109[11]'(by decide), liftRows110[12]'(by decide), liftRows109[28]'(by decide), liftRows110[28]'(by decide), liftRows109[7]'(by decide), liftRows110[8]'(by decide), liftRows109[24]'(by decide), liftRows110[24]'(by decide), liftRows109[15]'(by decide), liftRows110[16]'(by decide), liftRows110[0]'(by decide), liftRows111[0]'(by decide)]

private theorem alignedRows222 :
    localRows222.map (fun row => row.record.core) = localKeys222 := by rfl

private def localPlan222 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[34]'(by decide), batch0[61]'(by decide), batch1[0]'(by decide), batch1[24]'(by decide), batch1[31]'(by decide), batch1[33]'(by decide),
  batch3[54]'(by decide), batch5[36]'(by decide), batch10[2]'(by decide), batch17[6]'(by decide), batch17[60]'(by decide), batch18[17]'(by decide),
  batch20[40]'(by decide), batch21[45]'(by decide), batch27[63]'(by decide), batch28[9]'(by decide), batch31[31]'(by decide), batch33[52]'(by decide),
  batch34[13]'(by decide), batch39[22]'(by decide), batch39[25]'(by decide), batch39[35]'(by decide), batch40[61]'(by decide), batch40[63]'(by decide),
  batch45[40]'(by decide), batch46[30]'(by decide), batch46[52]'(by decide), batch62[38]'(by decide), batch86[22]'(by decide), batch97[56]'(by decide)
]
  ears := #[]
  accepted := localKeys222.contains
  exactCore := true

private def localIndex222 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17918743036439, 3, [0, 3, 7, 9], 21⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨22299672592919, 2, [0, 2, 6, 7, 8], 14⟩, ⟨26699799478807, 3, [0, 4, 8], 17⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩,
  ⟨17901559763479, 2, [0, 3, 4, 5, 9], 26⟩, ⟨17901563695639, 3, [0, 3, 5, 9], 31⟩, ⟨17901659640343, 3, [0, 6, 8, 9], 30⟩, ⟨17903777759767, 3, [0, 6, 9], 24⟩, ⟨17905854206487, 2, [0, 4, 5, 7, 9], 21⟩, ⟨17905862332951, 3, [0, 5, 9], 25⟩,
  ⟨17910220210711, 3, [0, 3, 4, 6], 30⟩, ⟨17918739108375, 3, [0, 4, 7, 9], 31⟩, ⟨18451315053079, 2, [0, 1, 4, 5, 6], 18⟩, ⟨18451318985239, 3, [0, 6, 8], 35⟩, ⟨19001137713687, 3, [0, 6, 8], 24⟩, ⟨20100582494743, 2, [0, 1, 4, 8, 9], 16⟩,
  ⟨20100594811415, 3, [0, 6, 8, 9], 29⟩, ⟨26697656451607, 3, [0, 4, 5, 8], 20⟩, ⟨26697664578071, 3, [0, 6, 8], 15⟩, ⟨26697685553687, 3, [6, 8, 9], 16⟩, ⟨31095702700567, 3, [0, 3, 8], 17⟩, ⟨31095732060695, 3, [0, 7, 8], 19⟩,
  ⟨17901571568151, 3, [0, 4, 8, 9], 29⟩, ⟨17901580210711, 3, [4, 8, 9], 28⟩, ⟨17901588337175, 3, [0, 6, 8, 9], 30⟩, ⟨17918747234839, 3, [0, 7, 8, 9], 31⟩, ⟨26697723302423, 3, [0, 6, 8], 24⟩, ⟨26697664582167, 3, [0, 8, 9], 23⟩
]

private theorem localIndexSound222 : checkSeedIndex localPlan222 localIndex222 = true :=
  index_of_summary_map localPlan222 (by decide +kernel)

private def localTags222 : Array Nat :=
  #[
  3831295851486814617343983044943342565509482891107762189, 4118643150061574700939772667093200868943460788114948137, 3927078284404074089276327960260508422094944006278283311, 4501768496800599021529891271886914362569172106491920426,
  3735507572652208844860029638419028466539236691649695749, 4022860808086749724913708113444569523505330109133946920, 3831295851488197546062852118365352698414474725008801835, 4118643150061574700851503620498108504110537171165380649,
  3160818821781011021501032532757997883363443549099327535, 393761582817708683802837471339877628463509685008597450786, 3927078284404074068174510350563953651092925228981686273, 4501768496800599021529892618765677105067414796366446634,
  4022860717232131899340704835551181792980033422173605917, 392797832009724038896020415564970578908540683699327270955, 3831295851486814617344305983856572018967819539685769259, 4118643150061574700944964963951735401424086105091342377,
  3927078284404074089281520257119043268170218576317055023, 4501768496800599021529891271886914362569172106491920426, 1825835087921279962476086814456401935147742730092482565, 4118643150060188369397556847851211903877053527262560280,
  4124595846362842629037262407944704769200022910456234031, 4501768496800599000376152045404252409644660463368339503, 4501768587319325802921730030797068460133265521553117189, 4022860717232131899340382847367515256927230967208284165,
  394138765607981691647083969134515861891417347641844891691, 4118643150060188369397556852778868771597613047972036651, 4124575385339919996396407556357046482983330695465992239, 3256601254607680139049466885754886161101569377641496623,
  3933031071470764688694190313179456918157134382712225831, 3735507663306125748410471498160711481428156238076248106, 4022860808064449319997544411242706194426903808570884136, 3160818912656544642904519845349460124635255065874989099,
  393953149054123320995090013014565528149385682403017031714, 3262542349707258232872598361397418883784884467649871913, 3933031071158554255914760480003681662639331012013195303, 392324859478780280832581763865405529357506066904781619242,
  17695534092313
]

private theorem localCoverage222 :
    indexedCliqueCoverage localPlan222 localIndex222 17901571559959 34976332280343 localTags222 = true := by decide +kernel

theorem localCovered222 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901571559959 x) (upper : packedSubset x 34976332280343)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan222 localIndex222 localIndexSound222
    localCoverage222 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows222 kept (equal rfl ▸ correct) noClique

private def localKeys223 : List Nat := [17901571559991, 17901571822135, 17901605114423, 17901605376567, 17903719043639, 17903719305783, 17903752598071, 17903752860215, 17910161494583, 17910161756727, 17910195049015, 17910195311159, 17912308978231, 17912309240375, 17912342532663, 17912342794807, 19001083187767, 19001083449911, 19001116742199, 19001117004343, 19003230671415, 19003230933559, 19003264225847, 19003264487991, 19009673122359, 19009673384503, 19009706676791, 19009706938935, 19011820606007, 19011820868151, 19011854160439, 19011854422583, 22299618071095, 22299618333239, 22299651625527, 22299651887671, 22301765554743, 22301765816887, 22301799109175, 22301799371319, 22308208005687, 22308208267831, 22308241560119, 22308241822263, 22310355489335, 22310355751479, 22310389043767, 22310389305911, 23399129698871, 23399129961015, 23399163253303, 23399163515447, 23401277182519, 23401277444663, 23401310736951, 23401310999095, 23407719633463, 23407719895607, 23407753187895, 23407753450039, 23409867117111, 23409867379255, 23409900671543, 23409900933687]

private def localRows223 : List LiftReceipt := [liftRows111[1]'(by decide), liftRows112[1]'(by decide), liftRows111[17]'(by decide), liftRows112[17]'(by decide), liftRows111[9]'(by decide), liftRows112[9]'(by decide), liftRows111[25]'(by decide), liftRows112[25]'(by decide), liftRows111[5]'(by decide), liftRows112[5]'(by decide), liftRows111[21]'(by decide), liftRows112[21]'(by decide), liftRows111[13]'(by decide), liftRows112[13]'(by decide), liftRows111[29]'(by decide), liftRows112[29]'(by decide), liftRows111[3]'(by decide), liftRows112[3]'(by decide), liftRows111[19]'(by decide), liftRows112[19]'(by decide), liftRows111[11]'(by decide), liftRows112[11]'(by decide), liftRows111[27]'(by decide), liftRows112[27]'(by decide), liftRows111[7]'(by decide), liftRows112[7]'(by decide), liftRows111[23]'(by decide), liftRows112[23]'(by decide), liftRows111[15]'(by decide), liftRows112[15]'(by decide), liftRows111[31]'(by decide), liftRows112[31]'(by decide), liftRows111[2]'(by decide), liftRows112[2]'(by decide), liftRows111[18]'(by decide), liftRows112[18]'(by decide), liftRows111[10]'(by decide), liftRows112[10]'(by decide), liftRows111[26]'(by decide), liftRows112[26]'(by decide), liftRows111[6]'(by decide), liftRows112[6]'(by decide), liftRows111[22]'(by decide), liftRows112[22]'(by decide), liftRows111[14]'(by decide), liftRows112[14]'(by decide), liftRows111[30]'(by decide), liftRows112[30]'(by decide), liftRows111[4]'(by decide), liftRows112[4]'(by decide), liftRows111[20]'(by decide), liftRows112[20]'(by decide), liftRows111[12]'(by decide), liftRows112[12]'(by decide), liftRows111[28]'(by decide), liftRows112[28]'(by decide), liftRows111[8]'(by decide), liftRows112[8]'(by decide), liftRows111[24]'(by decide), liftRows112[24]'(by decide), liftRows111[16]'(by decide), liftRows112[16]'(by decide), liftRows112[0]'(by decide), liftRows113[0]'(by decide)]

private theorem alignedRows223 :
    localRows223.map (fun row => row.record.core) = localKeys223 := by rfl

private def localPlan223 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[34]'(by decide), batch0[61]'(by decide), batch1[0]'(by decide), batch1[31]'(by decide), batch1[33]'(by decide), batch3[28]'(by decide),
  batch9[32]'(by decide), batch17[56]'(by decide), batch18[17]'(by decide), batch21[45]'(by decide), batch27[34]'(by decide), batch27[63]'(by decide),
  batch28[5]'(by decide), batch33[52]'(by decide), batch33[57]'(by decide), batch34[13]'(by decide), batch38[61]'(by decide), batch42[55]'(by decide),
  batch46[22]'(by decide), batch62[38]'(by decide)
]
  ears := #[]
  accepted := localKeys223.contains
  exactCore := true

private def localIndex223 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17918743036439, 3, [0, 3, 7, 9], 21⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨26699799478807, 3, [0, 4, 8], 17⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17901559501367, 2, [0, 3, 4, 5, 9], 26⟩,
  ⟨17901630276151, 3, [0, 6, 8, 9], 30⟩, ⟨17905854202423, 3, [0, 5, 7, 9], 39⟩, ⟨17905862332951, 3, [0, 5, 9], 25⟩, ⟨17918739108375, 3, [0, 4, 7, 9], 31⟩, ⟨18451314790967, 3, [1, 4, 9], 21⟩, ⟨18451315053079, 2, [0, 1, 4, 5, 6], 18⟩,
  ⟨18451318981175, 2, [0, 2, 6, 8, 9], 18⟩, ⟨20100582494743, 2, [0, 1, 4, 8, 9], 16⟩, ⟨20100586422839, 3, [6, 8, 9], 20⟩, ⟨20100594811415, 3, [0, 6, 8, 9], 29⟩, ⟨26697651999287, 3, [0, 8, 9], 24⟩, ⟨17901563179575, 3, [0, 4, 8, 9], 34⟩,
  ⟨17901579948599, 3, [0, 6, 8, 9], 30⟩, ⟨17918747234839, 3, [0, 7, 8, 9], 31⟩
]

private theorem localIndexSound223 : checkSeedIndex localPlan223 localIndex223 = true :=
  index_of_summary_map localPlan223 (by decide +kernel)

private def localTags223 : Array Nat :=
  #[
  3831295851486814617343983044943342565509482891107762189, 4118643150061573339779151202188137975886871788228575273, 3927078284404074089276327564114860036814333079601545263, 4501768496800599021509122005224612537790431052654379050,
  3735507572652208844844454173944304537526390970764693508, 4022860807997550827507988672138779285090411215153856552, 3831295851488203671119494894036654808302415513283133483, 4118643150061573339716843639885719822983576947763314729,
  2969248200949283611118257366075338675813795906273411119, 4501768587564634000105566885353886226400433867881250848, 393282675038138838537057385180391291034833025779802968080, 392702051038421301708248815282453002341877204146668572674,
  392516424344681697865327422012837997539078693175811444750, 4124591461857930636328507791966176568128075656033472520, 393761582727010172895070888134541636869698707036742615087, 4501768587297025057723199407655457607128653530075893772,
  393474238441981103032872728334033533608624556365409357828, 3160818821779622307883271846162133201347665424892301314, 393570020784401936787776094756147848221746347165685841954, 3262552580129515207253858720295646632951175175964590121,
  3933025225129704187104556962894652564970266433233092647, 3070987714495703012374708690685556382503246083748724778, 393851422694070722435405978604077295790086547669524807713, 393186889682264289502947622438524422324414239894137278477,
  393570003246382288816878768749627437694807745338544685090, 392995324816608176243647210123297768457361121707322638377, 4501768496800599000376152045404177440928872420400041984, 4501768587564634000105566885353961287348517428024512528,
  392702051038419920842372696095328944553712240796854194192, 392702051038421301708248815282453002343022543268767268907, 4118643150060188369397556847851211905023237121802702861, 4124591461857930636328507796885370861732273204830928943,
  4501768496800599000376152045404252428090560094967693359, 4501768587297025057723199407655532668073359390232219652, 1399602669081186363972493134749772744036356
]

private theorem localCoverage223 :
    indexedCliqueCoverage localPlan223 localIndex223 17901571559991 34976332280375 localTags223 = true := by decide +kernel

theorem localCovered223 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901571559991 x) (upper : packedSubset x 34976332280375)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan223 localIndex223 localIndexSound223
    localCoverage223 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows223 kept (equal rfl ▸ correct) noClique

private def localKeys224 : List Nat := []

private def localRows224 : List LiftReceipt := []

private theorem alignedRows224 :
    localRows224.map (fun row => row.record.core) = localKeys224 := by rfl

private def localPlan224 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[52]'(by decide), batch4[19]'(by decide), batch4[20]'(by decide), batch4[38]'(by decide), batch5[21]'(by decide), batch5[35]'(by decide),
  batch6[42]'(by decide), batch8[40]'(by decide), batch9[38]'(by decide), batch16[22]'(by decide), batch46[51]'(by decide), batch60[26]'(by decide)
]
  ears := #[]
  accepted := localKeys224.contains
  exactCore := true

private def localIndex224 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17905858134543, 3, [3, 8, 9], 24⟩, ⟨17901563171359, 2, [1, 4, 6, 8, 9], 30⟩, ⟨17901563171375, 2, [1, 4, 6, 8, 9], 29⟩, ⟨17901563179535, 2, [0, 1, 3, 4, 8], 28⟩, ⟨17901563433487, 2, [1, 4, 6, 8], 27⟩, ⟨17901563695631, 2, [1, 6, 8, 9], 26⟩,
  ⟨17901571559951, 3, [0, 1, 3, 8], 20⟩, ⟨17901596725775, 3, [6, 8, 9], 32⟩, ⟨17901630280207, 3, [4, 6, 8, 9], 24⟩, ⟨17903710654991, 3, [4, 6, 9], 32⟩, ⟨17901588337167, 3, [0, 1, 6, 8], 40⟩, ⟨17910161490447, 3, [6, 8, 9], 30⟩
]

private theorem localIndexSound224 : checkSeedIndex localPlan224 localIndex224 = true :=
  index_of_summary_map localPlan224 (by decide +kernel)

private def localTags224 : Array Nat :=
  #[
  392893592519759922376658875995936489882045656897849458692, 5987863597993371545125097185937843867677455741358091
]

private theorem localCoverage224 :
    indexedCliqueCoverage localPlan224 localIndex224 17901571559951 34976332280383 localTags224 = true := by decide +kernel

theorem localCovered224 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901571559951 x) (upper : packedSubset x 34976332280383)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan224 localIndex224 localIndexSound224
    localCoverage224 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows224 kept (equal rfl ▸ correct) noClique

private def localKeys225 : List Nat := [17901571560215, 17901605114647]

private def localRows225 : List LiftReceipt := [liftRows113[1]'(by decide), liftRows113[2]'(by decide)]

private theorem alignedRows225 :
    localRows225.map (fun row => row.record.core) = localKeys225 := by rfl

private def localPlan225 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[61]'(by decide), batch1[0]'(by decide), batch3[28]'(by decide), batch4[24]'(by decide), batch4[34]'(by decide), batch5[36]'(by decide),
  batch9[32]'(by decide), batch10[2]'(by decide), batch15[20]'(by decide), batch16[18]'(by decide), batch17[43]'(by decide), batch27[34]'(by decide),
  batch28[5]'(by decide), batch28[7]'(by decide), batch33[57]'(by decide), batch34[5]'(by decide), batch36[61]'(by decide), batch38[61]'(by decide),
  batch42[51]'(by decide), batch43[30]'(by decide), batch46[21]'(by decide), batch46[23]'(by decide), batch48[2]'(by decide), batch60[12]'(by decide),
  batch60[28]'(by decide), batch62[36]'(by decide), batch75[37]'(by decide), batch75[45]'(by decide), batch97[56]'(by decide)
]
  ears := #[]
  accepted := localKeys225.contains
  exactCore := true

private def localIndex225 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17918743036439, 3, [0, 3, 7, 9], 21⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨17901559501367, 2, [0, 3, 4, 5, 9], 26⟩, ⟨17901563171599, 3, [6, 8, 9], 32⟩, ⟨17901563175703, 2, [0, 3, 4, 8, 9], 28⟩, ⟨17901563695639, 3, [0, 3, 5, 9], 31⟩,
  ⟨17901630276151, 3, [0, 6, 8, 9], 30⟩, ⟨17901659640343, 3, [0, 6, 8, 9], 30⟩, ⟨17903706456887, 3, [0, 3, 4, 9], 29⟩, ⟨17903710651159, 3, [0, 6, 7, 9], 33⟩, ⟨17905853944599, 3, [0, 3, 7, 9], 29⟩, ⟨18451314790967, 3, [1, 4, 9], 21⟩,
  ⟨18451318981175, 2, [0, 2, 6, 8, 9], 18⟩, ⟨18451318981399, 3, [0, 8, 9], 28⟩, ⟨20100586422839, 3, [6, 8, 9], 20⟩, ⟨20100590617367, 3, [6, 8, 9], 21⟩, ⟨22299609678615, 3, [0, 3, 9], 23⟩, ⟨26697651999287, 3, [0, 8, 9], 24⟩,
  ⟨17901563171639, 3, [0, 3, 8, 9], 17⟩, ⟨17901563433751, 3, [0, 5, 8, 9], 32⟩, ⟨17901579944759, 3, [6, 8, 9], 28⟩, ⟨17901579948823, 3, [0, 6, 8, 9], 39⟩, ⟨17901634474775, 3, [0, 6, 8, 9], 35⟩, ⟨17910153102135, 3, [0, 3, 8, 9], 28⟩,
  ⟨17910161490711, 3, [0, 3, 8, 9], 22⟩, ⟨17918747230999, 3, [0, 7, 8, 9], 37⟩, ⟨19001074799383, 3, [0, 3, 8, 9], 19⟩, ⟨19001078993687, 3, [0, 3, 8, 9], 21⟩, ⟨26697664582167, 3, [0, 8, 9], 23⟩
]

private theorem localIndexSound225 : checkSeedIndex localPlan225 localIndex225 = true :=
  index_of_summary_map localPlan225 (by decide +kernel)

private def localTags225 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 394815172040507752057549033885376797215941613479797063713, 3735507572652208823695905105189937797248620945714712589, 3262540888183323559574371623935717485484770446052753448,
  1819864762099019842204965202150655199027804139461611544, 394042977329124784767949478568408004810869988927852838936, 3065036388863750209447575883029345637779966882661404688, 394910951550310229058304547564226904691747611840488800289,
  5990786645874968255510080554622500849583876504358924
]

private theorem localCoverage225 :
    indexedCliqueCoverage localPlan225 localIndex225 17901571560199 34976332280639 localTags225 = true := by decide +kernel

theorem localCovered225 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901571560199 x) (upper : packedSubset x 34976332280639)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan225 localIndex225 localIndexSound225
    localCoverage225 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows225 kept (equal rfl ▸ correct) noClique

private def localKeys226 : List Nat := []

private def localRows226 : List LiftReceipt := []

private theorem alignedRows226 :
    localRows226.map (fun row => row.record.core) = localKeys226 := by rfl

private def localPlan226 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch1[50]'(by decide), batch2[60]'(by decide), batch3[2]'(by decide), batch3[30]'(by decide), batch4[23]'(by decide), batch6[57]'(by decide),
  batch8[3]'(by decide), batch10[2]'(by decide), batch16[16]'(by decide), batch42[50]'(by decide), batch42[56]'(by decide), batch45[37]'(by decide),
  batch89[51]'(by decide), batch90[25]'(by decide)
]
  ears := #[]
  accepted := localKeys226.contains
  exactCore := true

private def localIndex226 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901558981527, 2, [0, 3, 4, 5, 6], 28⟩, ⟨17901559235479, 3, [0, 3, 5, 9], 35⟩, ⟨17901559239319, 2, [0, 3, 4, 5, 9], 27⟩, ⟨17901559501463, 3, [0, 3, 5, 9], 33⟩, ⟨17901563171471, 3, [6, 8, 9], 37⟩, ⟨17901575754391, 3, [0, 8, 9], 28⟩,
  ⟨17901592531607, 3, [0, 3, 6, 9], 24⟩, ⟨17901659640343, 3, [0, 6, 8, 9], 30⟩, ⟨17903710651031, 3, [0, 3, 5, 9], 33⟩, ⟨17901563171511, 3, [0, 3, 8, 9], 39⟩, ⟨17901563179671, 3, [0, 3, 4], 33⟩, ⟨17901571560087, 3, [0, 3, 8, 9], 24⟩,
  ⟨17901571560343, 3, [0, 3, 8, 9], 29⟩, ⟨17901638668951, 2, [0, 3, 6, 8, 9], 25⟩
]

private theorem localIndexSound226 : checkSeedIndex localPlan226 localIndex226 = true :=
  index_of_summary_map localPlan226 (by decide +kernel)

private def localTags226 : Array Nat :=
  #[
  393372487145612943730172802574946958380902211407810068488, 392707981902673517594395582201262988572599103464968687629, 5992248259009559780916966495164548544575423253839875
]

private theorem localCoverage226 :
    indexedCliqueCoverage localPlan226 localIndex226 17901571560071 34976332280767 localTags226 = true := by decide +kernel

theorem localCovered226 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901571560071 x) (upper : packedSubset x 34976332280767)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan226 localIndex226 localIndexSound226
    localCoverage226 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows226 kept (equal rfl ▸ correct) noClique

private def localKeys227 : List Nat := []

private def localRows227 : List LiftReceipt := []

private theorem alignedRows227 :
    localRows227.map (fun row => row.record.core) = localKeys227 := by rfl

private def localPlan227 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch4[22]'(by decide), batch4[23]'(by decide), batch45[31]'(by decide), batch45[36]'(by decide)
]
  ears := #[]
  accepted := localKeys227.contains
  exactCore := true

private def localIndex227 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901563171415, 3, [0, 3, 8, 9], 36⟩, ⟨17901563171471, 3, [6, 8, 9], 37⟩, ⟨17901571556175, 3, [1, 6, 8, 9], 40⟩, ⟨17901571560015, 3, [1, 6, 8], 35⟩
]

private theorem localIndexSound227 : checkSeedIndex localPlan227 localIndex227 = true :=
  index_of_summary_map localPlan227 (by decide +kernel)

private def localTags227 : Array Nat :=
  #[
  392516406716008126865662372621977753901736584553987309575, 5630152583153605778650823852040
]

private theorem localCoverage227 :
    indexedCliqueCoverage localPlan227 localIndex227 17901571560007 34976332280831 localTags227 = true := by decide +kernel

theorem localCovered227 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901571560007 x) (upper : packedSubset x 34976332280831)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan227 localIndex227 localIndexSound227
    localCoverage227 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows227 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8

namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys228 : List Nat := []

private def localRows228 : List LiftReceipt := []

private theorem alignedRows228 :
    localRows228.map (fun row => row.record.core) = localKeys228 := by rfl

private def localPlan228 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  
]
  ears := #[]
  accepted := localKeys228.contains
  exactCore := true

private def localIndex228 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound228 : checkSeedIndex localPlan228 localIndex228 = true :=
  index_of_summary_map localPlan228 (by decide +kernel)

private def localTags228 : Array Nat :=
  #[
  46
]

private theorem localCoverage228 :
    indexedCliqueCoverage localPlan228 localIndex228 17901571557895 34976332278311 localTags228 = true := by decide +kernel

theorem localCovered228 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901571557895 x) (upper : packedSubset x 34976332278311)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan228 localIndex228 localIndexSound228
    localCoverage228 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows228 kept (equal rfl ▸ correct) noClique

private def localKeys229 : List Nat := [17901571557911, 17901571820055, 17901605112343, 17901605374487, 17901638666775, 17903719041559, 17903719303703, 17903752595991, 17903752858135, 17910161492503, 17910161754647, 17910195046935, 17910195309079, 17912308976151, 17912309238295, 17912342530583, 17912342792727, 19001083185687, 19001083447831, 19001116740119, 19001117002263, 19003230669335, 19003230931479, 19003264223767, 19003264485911, 19009673120279, 19009673382423, 19009706674711, 19009706936855, 19011820603927, 19011820866071, 19011854158359, 19011854420503, 22299618069015, 22299618331159, 22299651623447, 22299651885591, 22301765552663, 22301765814807, 22301799107095, 22301799369239, 22308208003607, 22308208265751, 22308241558039, 22308241820183, 22310355487255, 22310355749399, 22310389041687, 22310389303831, 23399129696791, 23399129958935, 23399163251223, 23399163513367, 23401277180439, 23401277442583, 23401310734871, 23401310997015, 23407719631383, 23407719893527, 23407753185815, 23407753447959, 23409867115031, 23409867377175, 23409900669463, 23409900931607]

private def localRows229 : List LiftReceipt := [liftRows113[3]'(by decide), liftRows114[4]'(by decide), liftRows113[20]'(by decide), liftRows114[20]'(by decide), liftRows113[19]'(by decide), liftRows113[11]'(by decide), liftRows114[12]'(by decide), liftRows113[28]'(by decide), liftRows114[28]'(by decide), liftRows113[7]'(by decide), liftRows114[8]'(by decide), liftRows113[24]'(by decide), liftRows114[24]'(by decide), liftRows113[15]'(by decide), liftRows114[16]'(by decide), liftRows114[0]'(by decide), liftRows115[0]'(by decide), liftRows113[5]'(by decide), liftRows114[6]'(by decide), liftRows113[22]'(by decide), liftRows114[22]'(by decide), liftRows113[13]'(by decide), liftRows114[14]'(by decide), liftRows113[30]'(by decide), liftRows114[30]'(by decide), liftRows113[9]'(by decide), liftRows114[10]'(by decide), liftRows113[26]'(by decide), liftRows114[26]'(by decide), liftRows113[17]'(by decide), liftRows114[18]'(by decide), liftRows114[2]'(by decide), liftRows115[2]'(by decide), liftRows113[4]'(by decide), liftRows114[5]'(by decide), liftRows113[21]'(by decide), liftRows114[21]'(by decide), liftRows113[12]'(by decide), liftRows114[13]'(by decide), liftRows113[29]'(by decide), liftRows114[29]'(by decide), liftRows113[8]'(by decide), liftRows114[9]'(by decide), liftRows113[25]'(by decide), liftRows114[25]'(by decide), liftRows113[16]'(by decide), liftRows114[17]'(by decide), liftRows114[1]'(by decide), liftRows115[1]'(by decide), liftRows113[6]'(by decide), liftRows114[7]'(by decide), liftRows113[23]'(by decide), liftRows114[23]'(by decide), liftRows113[14]'(by decide), liftRows114[15]'(by decide), liftRows113[31]'(by decide), liftRows114[31]'(by decide), liftRows113[10]'(by decide), liftRows114[11]'(by decide), liftRows113[27]'(by decide), liftRows114[27]'(by decide), liftRows113[18]'(by decide), liftRows114[19]'(by decide), liftRows114[3]'(by decide), liftRows115[3]'(by decide)]

private theorem alignedRows229 :
    localRows229.map (fun row => row.record.core) = localKeys229 := by rfl

private def localPlan229 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[34]'(by decide), batch0[61]'(by decide), batch1[0]'(by decide), batch1[24]'(by decide), batch1[31]'(by decide), batch1[33]'(by decide),
  batch5[34]'(by decide), batch7[22]'(by decide), batch7[40]'(by decide), batch10[1]'(by decide), batch17[1]'(by decide), batch17[59]'(by decide),
  batch18[8]'(by decide), batch18[21]'(by decide), batch20[40]'(by decide), batch22[17]'(by decide), batch22[30]'(by decide), batch28[8]'(by decide),
  batch28[18]'(by decide), batch34[7]'(by decide), batch34[12]'(by decide), batch34[13]'(by decide), batch39[22]'(by decide), batch39[25]'(by decide),
  batch39[34]'(by decide), batch40[61]'(by decide), batch45[39]'(by decide), batch75[57]'(by decide), batch86[21]'(by decide), batch87[54]'(by decide)
]
  ears := #[]
  accepted := localKeys229.contains
  exactCore := true

private def localIndex229 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17918743036439, 3, [0, 3, 7, 9], 21⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨22299672592919, 2, [0, 2, 6, 7, 8], 14⟩, ⟨26699799478807, 3, [0, 4, 8], 17⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩,
  ⟨17901563693591, 3, [0, 3, 4, 5], 31⟩, ⟨17901576014343, 2, [0, 1, 3, 4, 6], 25⟩, ⟨17901579946519, 3, [3, 4, 6, 8], 31⟩, ⟨17901659638295, 3, [0, 3, 4, 6], 25⟩, ⟨17903773567511, 3, [0, 4, 6, 9], 33⟩, ⟨17905854204439, 3, [0, 4, 5, 7], 35⟩,
  ⟨17905858136599, 3, [0, 3, 9], 23⟩, ⟨17905866523159, 3, [0, 3, 8, 9], 35⟩, ⟨17910220210711, 3, [0, 3, 4, 6], 30⟩, ⟨17920886327831, 3, [0, 4, 7, 9], 31⟩, ⟨17927329038871, 3, [0, 1, 5, 7], 25⟩, ⟨18451318983191, 3, [3, 4, 8], 20⟩,
  ⟨18451323177495, 3, [6, 8, 9], 25⟩, ⟨20100590619159, 3, [0, 6, 8, 9], 20⟩, ⟨20100590879255, 2, [0, 1, 4, 6], 16⟩, ⟨20100594811415, 3, [0, 6, 8, 9], 29⟩, ⟨26697656451607, 3, [0, 4, 5, 8], 20⟩, ⟨26697664578071, 3, [0, 6, 8], 15⟩,
  ⟨26697685551639, 3, [0, 3, 6, 8], 20⟩, ⟨31095702700567, 3, [0, 3, 8], 17⟩, ⟨17901571566103, 3, [0, 3, 4, 8], 29⟩, ⟨19001137711639, 3, [0, 3, 6, 8], 33⟩, ⟨26697723300375, 3, [0, 3, 6, 8], 21⟩, ⟨27797163624983, 3, [0, 3, 8], 26⟩
]

private theorem localIndexSound229 : checkSeedIndex localPlan229 localIndex229 = true :=
  index_of_summary_map localPlan229 (by decide +kernel)

private def localTags229 : Array Nat :=
  #[
  3831295851486814617343983044943342565509482891107762189, 4118643150061575041237716478607268870543891929999474729, 3927078284404074089276328118718042431783466043669545007, 4501768496800599021535083568745449190197702602821140522,
  3735507572652208844865221935279981164253740520037879813, 4022860808109050470112238736586105241777978470639927336, 3831295851488197546073236791310584867935873311211192363, 4118643150061575041133870541436571967485144602933592105,
  3160818821781011361721092129079739883808312434723455023, 393953160836857231295262895581946112708847891975634354210, 3927078284404074068174510350563953651093206708253495297, 4501768496800599021535085074080536961225464904713699370,
  4022860717232131899340704835553599663066288229209280536, 392797832009724038896020415644198741422805021292871221291, 3831295851486814617344306063084734588572670829335085099, 4118643150061575041232524181748733692427224033188773929,
  3927078284404074089281520494804739755229590059832836143, 4501768496800599021535083568745449190197702602821140522, 1825833626018229558292368908883086241387797100131717125, 4118643150060188369397556847851211903877053527262560280,
  4124600230867754621746017019001620825028543357732126767, 4501768496800599000376152045404252409645504896888602671, 4501768587319325802921730030797068497026753668972220421, 4022860717232131899340382847367515275374819483027968005,
  394426108521894045808026159360566496669333380301866336299, 4118643150060188369397556852781286697024381563997978667, 4124575385339919996396407556359464334622559953815404591, 3256601254607680139049466885756095123815798067027050543,
  3933033994540941586095618827658217048334131559727104039, 3735507663306127109550324013316122532977504163369517098, 4022860808109050810394605657525777630972200531582844968, 3160818912678845388123819893609622696215038193329700907,
  394144715381236469095109137894589419429072675250075271202, 3262542349796462234529398507354556685225123919094743081, 3933035455663466248623515091058179811488389979810824231, 392324860940281919524629726643419820410173107776774668330,
  17704124026887
]

private theorem localCoverage229 :
    indexedCliqueCoverage localPlan229 localIndex229 17901571557911 34976332278295 localTags229 = true := by decide +kernel

theorem localCovered229 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901571557911 x) (upper : packedSubset x 34976332278295)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan229 localIndex229 localIndexSound229
    localCoverage229 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows229 kept (equal rfl ▸ correct) noClique

private def localKeys230 : List Nat := [17901571557943, 17901571820087, 17901605112375, 17901605374519, 17903719041591, 17903719303735, 17903752596023, 17903752858167, 17910161492535, 17910161754679, 17910195046967, 17910195309111, 17912308976183, 17912309238327, 17912342530615, 17912342792759, 19001083185719, 19001083447863, 19001116740151, 19001117002295, 19003230669367, 19003230931511, 19003264223799, 19003264485943, 19009673120311, 19009673382455, 19009706674743, 19009706936887, 19011820603959, 19011820866103, 19011854158391, 19011854420535, 22299618069047, 22299618331191, 22299651623479, 22299651885623, 22301765552695, 22301765814839, 22301799107127, 22301799369271, 22308208003639, 22308208265783, 22308241558071, 22308241820215, 22310355487287, 22310355749431, 22310389041719, 22310389303863, 23399129696823, 23399129958967, 23399163251255, 23399163513399, 23401277180471, 23401277442615, 23401310734903, 23401310997047, 23407719631415, 23407719893559, 23407753185847, 23407753447991, 23409867115063, 23409867377207, 23409900669495, 23409900931639]

private def localRows230 : List LiftReceipt := [liftRows115[4]'(by decide), liftRows116[4]'(by decide), liftRows115[20]'(by decide), liftRows116[20]'(by decide), liftRows115[12]'(by decide), liftRows116[12]'(by decide), liftRows115[28]'(by decide), liftRows116[28]'(by decide), liftRows115[8]'(by decide), liftRows116[8]'(by decide), liftRows115[24]'(by decide), liftRows116[24]'(by decide), liftRows115[16]'(by decide), liftRows116[16]'(by decide), liftRows116[0]'(by decide), liftRows117[0]'(by decide), liftRows115[6]'(by decide), liftRows116[6]'(by decide), liftRows115[22]'(by decide), liftRows116[22]'(by decide), liftRows115[14]'(by decide), liftRows116[14]'(by decide), liftRows115[30]'(by decide), liftRows116[30]'(by decide), liftRows115[10]'(by decide), liftRows116[10]'(by decide), liftRows115[26]'(by decide), liftRows116[26]'(by decide), liftRows115[18]'(by decide), liftRows116[18]'(by decide), liftRows116[2]'(by decide), liftRows117[2]'(by decide), liftRows115[5]'(by decide), liftRows116[5]'(by decide), liftRows115[21]'(by decide), liftRows116[21]'(by decide), liftRows115[13]'(by decide), liftRows116[13]'(by decide), liftRows115[29]'(by decide), liftRows116[29]'(by decide), liftRows115[9]'(by decide), liftRows116[9]'(by decide), liftRows115[25]'(by decide), liftRows116[25]'(by decide), liftRows115[17]'(by decide), liftRows116[17]'(by decide), liftRows116[1]'(by decide), liftRows117[1]'(by decide), liftRows115[7]'(by decide), liftRows116[7]'(by decide), liftRows115[23]'(by decide), liftRows116[23]'(by decide), liftRows115[15]'(by decide), liftRows116[15]'(by decide), liftRows115[31]'(by decide), liftRows116[31]'(by decide), liftRows115[11]'(by decide), liftRows116[11]'(by decide), liftRows115[27]'(by decide), liftRows116[27]'(by decide), liftRows115[19]'(by decide), liftRows116[19]'(by decide), liftRows116[3]'(by decide), liftRows117[3]'(by decide)]

private theorem alignedRows230 :
    localRows230.map (fun row => row.record.core) = localKeys230 := by rfl

private def localPlan230 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[34]'(by decide), batch0[61]'(by decide), batch1[0]'(by decide), batch1[31]'(by decide), batch1[33]'(by decide), batch1[52]'(by decide),
  batch3[22]'(by decide), batch7[22]'(by decide), batch7[40]'(by decide), batch8[63]'(by decide), batch9[32]'(by decide), batch17[56]'(by decide),
  batch18[8]'(by decide), batch18[21]'(by decide), batch21[25]'(by decide), batch27[31]'(by decide), batch33[57]'(by decide), batch34[12]'(by decide),
  batch34[13]'(by decide), batch39[14]'(by decide), batch39[22]'(by decide), batch39[34]'(by decide), batch40[59]'(by decide), batch87[54]'(by decide)
]
  ears := #[]
  accepted := localKeys230.contains
  exactCore := true

private def localIndex230 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17918743036439, 3, [0, 3, 7, 9], 21⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨26699799478807, 3, [0, 4, 8], 17⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17901558983223, 3, [0, 1, 4, 9], 35⟩,
  ⟨17901559499319, 2, [0, 3, 4, 5, 9], 26⟩, ⟨17901576014343, 2, [0, 1, 3, 4, 6], 25⟩, ⟨17901579946519, 3, [3, 4, 6, 8], 31⟩, ⟨17901626083895, 3, [0, 3, 4, 6], 25⟩, ⟨17901630276151, 3, [0, 6, 8, 9], 30⟩, ⟨17905854202423, 3, [0, 5, 7, 9], 39⟩,
  ⟨17905858136599, 3, [0, 3, 9], 23⟩, ⟨17905866523159, 3, [0, 3, 8, 9], 35⟩, ⟨17918738844215, 3, [0, 3, 6, 7], 25⟩, ⟨18451314788919, 2, [0, 1, 4, 8, 9], 18⟩, ⟨20100586422839, 3, [6, 8, 9], 20⟩, ⟨20100590879255, 2, [0, 1, 4, 6], 16⟩,
  ⟨20100594811415, 3, [0, 6, 8, 9], 29⟩, ⟨26697656189495, 3, [6, 8, 9], 17⟩, ⟨26697656451607, 3, [0, 4, 5, 8], 20⟩, ⟨26697685551639, 3, [0, 3, 6, 8], 20⟩, ⟨31095698506295, 3, [0, 1, 7, 8], 22⟩, ⟨27797163624983, 3, [0, 3, 8], 26⟩
]

private theorem localIndexSound230 : checkSeedIndex localPlan230 localIndex230 = true :=
  index_of_summary_map localPlan230 (by decide +kernel)

private def localTags230 : Array Nat :=
  #[
  3831295851486814617343983044943342565509482891107762189, 4118643150061574020359461934640669440861910361881313321, 3927078284404074089276327960258090570455714747928215599, 4501768496800599021519506598941682193047492045312819242,
  3735507572652208844865222965243675942710386281654456324, 4022860808042154359599251444052631501883352528775086120, 3831295851488201969733621932100590213018393828289085483, 4118643150061574020281577481762646749732791811299737641,
  2969248201016187548099722593587703329613982336142278703, 4501768587631536235701158754778493381218378952399192096, 393761582817774207193092858545593919249964850842600214549, 392702051038421301708248815282453002341877204146668572674,
  392516428729253512093631768493317102842745697228127014928, 4124598769366117290843098810390340149543173935696187405, 394048932948430713710553630704849157561184971392051118127, 4501768587297025057723199407655457607128653530075893775,
  393761585740398369186523673012678714729402128918616608772, 3160818821779622307883271846162133219791594766014943234, 393857369544320840272345534529053466541692530863813099554, 3262559887749206608628972804677018580154435838616928297,
  3933029609634616179813311573949150713819325401030721575, 3070993560613757423129271492320559003011118227398524970, 394234546579287196011125033044618726939489662177143554081, 393665800384880633436719868875573057239294656183345418256,
  393953127131598761031468355506415014990712430119090585634, 393378456009422039454674978074829506061269927940628021289, 4501768496800599000376152045404177440928872420400041984, 4501768587653836980899689377920104215780468995083931668,
  392702051038419920842372696095328944553712240814034325524, 392702051038421301708248815282453002343023669168674111531, 4118643150060188369397556847851211905024363021709807633, 4124597307864479959940180611629537503929786640098394159,
  4501768496800599000376152045404252428091686012054798383, 4501768587297025057723199407655532741860335685070426116, 1395519285869560451158177147253870889603076
]

private theorem localCoverage230 :
    indexedCliqueCoverage localPlan230 localIndex230 17901571557943 34976332278327 localTags230 = true := by decide +kernel

theorem localCovered230 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901571557943 x) (upper : packedSubset x 34976332278327)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan230 localIndex230 localIndexSound230
    localCoverage230 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows230 kept (equal rfl ▸ correct) noClique

private def localKeys231 : List Nat := []

private def localRows231 : List LiftReceipt := []

private theorem alignedRows231 :
    localRows231.map (fun row => row.record.core) = localKeys231 := by rfl

private def localPlan231 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch6[41]'(by decide)
]
  ears := #[]
  accepted := localKeys231.contains
  exactCore := true

private def localIndex231 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901571557903, 3, [4, 6, 8, 9], 38⟩
]

private theorem localIndexSound231 : checkSeedIndex localPlan231 localIndex231 = true :=
  index_of_summary_map localPlan231 (by decide +kernel)

private def localTags231 : Array Nat :=
  #[
  4096
]

private theorem localCoverage231 :
    indexedCliqueCoverage localPlan231 localIndex231 17901571557903 34976332278335 localTags231 = true := by decide +kernel

theorem localCovered231 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901571557903 x) (upper : packedSubset x 34976332278335)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan231 localIndex231 localIndexSound231
    localCoverage231 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows231 kept (equal rfl ▸ correct) noClique

private def localKeys232 : List Nat := [17901571558167, 17901605112599]

private def localRows232 : List LiftReceipt := [liftRows117[4]'(by decide), liftRows117[5]'(by decide)]

private theorem alignedRows232 :
    localRows232.map (fun row => row.record.core) = localKeys232 := by rfl

private def localPlan232 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[34]'(by decide), batch0[61]'(by decide), batch1[0]'(by decide), batch1[52]'(by decide), batch1[56]'(by decide), batch3[22]'(by decide),
  batch3[25]'(by decide), batch4[16]'(by decide), batch6[55]'(by decide), batch9[32]'(by decide), batch15[20]'(by decide), batch15[28]'(by decide),
  batch17[58]'(by decide), batch18[7]'(by decide), batch21[44]'(by decide), batch28[7]'(by decide), batch30[46]'(by decide), batch34[5]'(by decide),
  batch36[61]'(by decide), batch39[34]'(by decide), batch42[46]'(by decide), batch45[0]'(by decide), batch47[53]'(by decide), batch60[7]'(by decide),
  batch60[28]'(by decide), batch75[35]'(by decide), batch89[18]'(by decide), batch97[55]'(by decide)
]
  ears := #[]
  accepted := localKeys232.contains
  exactCore := true

private def localIndex232 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17918743036439, 3, [0, 3, 7, 9], 21⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨17901558983223, 3, [0, 1, 4, 9], 35⟩, ⟨17901558983447, 3, [0, 1, 4, 9], 38⟩, ⟨17901559499319, 2, [0, 3, 4, 5, 9], 26⟩,
  ⟨17901559499543, 3, [0, 3, 4, 5], 37⟩, ⟨17901563169551, 2, [1, 6, 8, 9], 31⟩, ⟨17901575752471, 3, [0, 6, 8, 9], 30⟩, ⟨17901630276151, 3, [0, 6, 8, 9], 30⟩, ⟨17903706456887, 3, [0, 3, 4, 9], 29⟩, ⟨17903706458903, 3, [0, 4, 7, 9], 32⟩,
  ⟨17905854202647, 3, [0, 5, 7, 9], 37⟩, ⟨17905858134807, 3, [0, 3, 5, 9], 41⟩, ⟨17918739104535, 3, [0, 5, 7, 9], 33⟩, ⟨18451318981399, 3, [0, 8, 9], 28⟩, ⟨19001070863127, 3, [0, 5, 7], 21⟩, ⟨20100590617367, 3, [6, 8, 9], 21⟩,
  ⟨22299609678615, 3, [0, 3, 9], 23⟩, ⟨26697685551639, 3, [0, 3, 6, 8], 20⟩, ⟨17901563169591, 3, [0, 3, 8, 9], 24⟩, ⟨17901567626007, 3, [0, 4, 5, 9], 20⟩, ⟨17901630278423, 3, [0, 4, 5, 6], 29⟩, ⟨17910149171991, 3, [0, 4, 7, 9], 36⟩,
  ⟨17910161490711, 3, [0, 3, 8, 9], 22⟩, ⟨19001074797335, 3, [0, 3, 9], 23⟩, ⟨17901563431719, 3, [0, 3, 8, 9], 32⟩, ⟨26697664580119, 3, [0, 6, 8, 9], 26⟩
]

private theorem localIndexSound232 : checkSeedIndex localPlan232 localIndex232 = true :=
  index_of_summary_map localPlan232 (by decide +kernel)

private def localTags232 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 394719393992251509815822167928894176297702170887769423905, 3735507572652208823695905105189937834142953518064013327, 3262542349729561700320001984189209062973076478634819624,
  2969248110027757063384220981167193510228062697670447128, 2496291656204135204901253062712019425319805697375928352, 393474250133950983118365636675393152865205817716210925599, 2969248110027757063383897408405769394587081987323858955,
  392803761412453700294252389583227396012879792866922729492, 17622519451674
]

private theorem localCoverage232 :
    indexedCliqueCoverage localPlan232 localIndex232 17901571558151 34976332278591 localTags232 = true := by decide +kernel

theorem localCovered232 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901571558151 x) (upper : packedSubset x 34976332278591)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan232 localIndex232 localIndexSound232
    localCoverage232 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows232 kept (equal rfl ▸ correct) noClique

private def localKeys233 : List Nat := [17901571558039, 17901605112471, 22299618069143]

private def localRows233 : List LiftReceipt := [liftRows117[6]'(by decide), liftRows117[8]'(by decide), liftRows117[7]'(by decide)]

private theorem alignedRows233 :
    localRows233.map (fun row => row.record.core) = localKeys233 := by rfl

private def localPlan233 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[61]'(by decide), batch1[0]'(by decide), batch1[50]'(by decide), batch2[60]'(by decide), batch4[15]'(by decide), batch5[16]'(by decide),
  batch5[34]'(by decide), batch7[40]'(by decide), batch15[26]'(by decide), batch18[8]'(by decide), batch18[16]'(by decide), batch27[32]'(by decide),
  batch31[2]'(by decide), batch34[4]'(by decide), batch39[34]'(by decide), batch40[61]'(by decide), batch42[44]'(by decide), batch45[38]'(by decide),
  batch47[52]'(by decide), batch60[21]'(by decide), batch81[62]'(by decide), batch85[48]'(by decide), batch89[50]'(by decide)
]
  ears := #[]
  accepted := localKeys233.contains
  exactCore := true

private def localIndex233 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17918743036439, 3, [0, 3, 7, 9], 21⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨17901558981527, 2, [0, 3, 4, 5, 6], 28⟩, ⟨17901559235479, 3, [0, 3, 5, 9], 35⟩, ⟨17901563169423, 3, [6, 8, 9], 43⟩, ⟨17901563429527, 3, [3, 5, 7, 8], 35⟩,
  ⟨17901563693591, 3, [0, 3, 4, 5], 31⟩, ⟨17901579946519, 3, [3, 4, 6, 8], 31⟩, ⟨17903706458775, 3, [0, 3, 4, 9], 27⟩, ⟨17905858136599, 3, [0, 3, 9], 23⟩, ⟨17905862328983, 3, [0, 3, 5, 9], 35⟩, ⟨18451314789015, 2, [0, 2, 3, 5, 6], 18⟩,
  ⟨19001078989463, 3, [0, 3, 5, 8], 24⟩, ⟨20100590617239, 3, [0, 6, 8, 9], 20⟩, ⟨26697685551639, 3, [0, 3, 6, 8], 20⟩, ⟨31095702700567, 3, [0, 3, 8], 17⟩, ⟨17901563169463, 3, [0, 3, 8, 9], 47⟩, ⟨17901571564183, 3, [0, 3, 4, 8], 39⟩,
  ⟨17901630278295, 3, [0, 3, 4, 6], 26⟩, ⟨17910157298327, 3, [0, 3, 6, 9], 24⟩, ⟨22299647427223, 3, [0, 3, 5, 8], 32⟩, ⟨26697660385943, 3, [0, 2, 8, 9], 16⟩, ⟨17901571558295, 3, [0, 3, 8, 9], 29⟩
]

private theorem localIndexSound233 : checkSeedIndex localPlan233 localIndex233 = true :=
  index_of_summary_map localPlan233 (by decide +kernel)

private def localTags233 : Array Nat :=
  #[
  2969248110027757063383897408405693854028420031537414152, 4501768587676137726098220001061564817763675675411152928, 3065036388863754292835978855057908519563858046473801743, 393474235519336022861520629428678265633555266837290287137,
  392707992133341085147968401800908185700043772920160391179, 5992248415115456745750556361536301102765745430069251
]

private theorem localCoverage233 :
    indexedCliqueCoverage localPlan233 localIndex233 17901571558023 34976332278719 localTags233 = true := by decide +kernel

theorem localCovered233 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901571558023 x) (upper : packedSubset x 34976332278719)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan233 localIndex233 localIndexSound233
    localCoverage233 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows233 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8

namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys234 : List Nat := []

private def localRows234 : List LiftReceipt := []

private theorem alignedRows234 :
    localRows234.map (fun row => row.record.core) = localKeys234 := by rfl

private def localPlan234 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch1[53]'(by decide), batch2[59]'(by decide), batch3[25]'(by decide), batch4[13]'(by decide), batch42[43]'(by decide), batch42[45]'(by decide),
  batch45[35]'(by decide)
]
  ears := #[]
  accepted := localKeys234.contains
  exactCore := true

private def localIndex234 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901558983255, 2, [0, 1, 2, 4, 9], 28⟩, ⟨17901559235159, 3, [0, 3, 5, 9], 44⟩, ⟨17901559499543, 3, [0, 3, 4, 5], 37⟩, ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩, ⟨17901563169399, 3, [0, 3, 8, 9], 41⟩, ⟨17901563169495, 3, [0, 2, 3, 9], 33⟩,
  ⟨17901571557975, 3, [0, 3, 8, 9], 28⟩
]

private theorem localIndexSound234 : checkSeedIndex localPlan234 localIndex234 = true :=
  index_of_summary_map localPlan234 (by decide +kernel)

private def localTags234 : Array Nat :=
  #[
  392707968748958076249421923074216283783629797061751734279, 392324846325265542110938977837264092971483230727315853315, 24181331601124515246008482196929189711876
]

private theorem localCoverage234 :
    indexedCliqueCoverage localPlan234 localIndex234 17901571557959 34976332278783 localTags234 = true := by decide +kernel

theorem localCovered234 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901571557959 x) (upper : packedSubset x 34976332278783)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan234 localIndex234 localIndexSound234
    localCoverage234 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows234 kept (equal rfl ▸ correct) noClique

private def localKeys235 : List Nat := []

private def localRows235 : List LiftReceipt := []

private theorem alignedRows235 :
    localRows235.map (fun row => row.record.core) = localKeys235 := by rfl

private def localPlan235 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  
]
  ears := #[]
  accepted := localKeys235.contains
  exactCore := true

private def localIndex235 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound235 : checkSeedIndex localPlan235 localIndex235 = true :=
  index_of_summary_map localPlan235 (by decide +kernel)

private def localTags235 : Array Nat :=
  #[
  46
]

private theorem localCoverage235 :
    indexedCliqueCoverage localPlan235 localIndex235 17901571561991 34976332282407 localTags235 = true := by decide +kernel

theorem localCovered235 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901571561991 x) (upper : packedSubset x 34976332282407)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan235 localIndex235 localIndexSound235
    localCoverage235 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows235 kept (equal rfl ▸ correct) noClique

private def localKeys236 : List Nat := [17901571562007, 17901571824151, 17901605116439, 17901605378583, 17903719045655, 17903719307799, 17903752600087, 17903752862231, 17910161496599, 17910161758743, 17910195051031, 17910195313175, 17912308980247, 17912309242391, 17912342534679, 17912342796823, 19001083189783, 19001083451927, 19001116744215, 19001117006359, 19003230673431, 19003230935575, 19003264227863, 19003264490007, 19009673124375, 19009673386519, 19009706678807, 19009706940951, 19011820608023, 19011820870167, 19011854162455, 19011854424599, 22299618073111, 22299618335255, 22299651627543, 22299651889687, 22301765556759, 22301765818903, 22301799111191, 22301799373335, 22308208007703, 22308208269847, 22308241562135, 22308241824279, 22310355491351, 22310355753495, 22310389045783, 22310389307927, 23399129700887, 23399129963031, 23399163255319, 23399163517463, 23401277184535, 23401277446679, 23401310738967, 23401311001111, 23407719635479, 23407719897623, 23407753189911, 23407753452055, 23409867119127, 23409867381271, 23409900673559, 23409900935703]

private def localRows236 : List LiftReceipt := [liftRows117[9]'(by decide), liftRows118[9]'(by decide), liftRows117[25]'(by decide), liftRows118[25]'(by decide), liftRows117[17]'(by decide), liftRows118[17]'(by decide), liftRows118[1]'(by decide), liftRows119[1]'(by decide), liftRows117[13]'(by decide), liftRows118[13]'(by decide), liftRows117[29]'(by decide), liftRows118[29]'(by decide), liftRows117[21]'(by decide), liftRows118[21]'(by decide), liftRows118[5]'(by decide), liftRows119[5]'(by decide), liftRows117[11]'(by decide), liftRows118[11]'(by decide), liftRows117[27]'(by decide), liftRows118[27]'(by decide), liftRows117[19]'(by decide), liftRows118[19]'(by decide), liftRows118[3]'(by decide), liftRows119[3]'(by decide), liftRows117[15]'(by decide), liftRows118[15]'(by decide), liftRows117[31]'(by decide), liftRows118[31]'(by decide), liftRows117[23]'(by decide), liftRows118[23]'(by decide), liftRows118[7]'(by decide), liftRows119[7]'(by decide), liftRows117[10]'(by decide), liftRows118[10]'(by decide), liftRows117[26]'(by decide), liftRows118[26]'(by decide), liftRows117[18]'(by decide), liftRows118[18]'(by decide), liftRows118[2]'(by decide), liftRows119[2]'(by decide), liftRows117[14]'(by decide), liftRows118[14]'(by decide), liftRows117[30]'(by decide), liftRows118[30]'(by decide), liftRows117[22]'(by decide), liftRows118[22]'(by decide), liftRows118[6]'(by decide), liftRows119[6]'(by decide), liftRows117[12]'(by decide), liftRows118[12]'(by decide), liftRows117[28]'(by decide), liftRows118[28]'(by decide), liftRows117[20]'(by decide), liftRows118[20]'(by decide), liftRows118[4]'(by decide), liftRows119[4]'(by decide), liftRows117[16]'(by decide), liftRows118[16]'(by decide), liftRows118[0]'(by decide), liftRows119[0]'(by decide), liftRows117[24]'(by decide), liftRows118[24]'(by decide), liftRows118[8]'(by decide), liftRows119[8]'(by decide)]

private theorem alignedRows236 :
    localRows236.map (fun row => row.record.core) = localKeys236 := by rfl

private def localPlan236 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[34]'(by decide), batch0[61]'(by decide), batch1[0]'(by decide), batch1[31]'(by decide), batch1[33]'(by decide), batch3[31]'(by decide),
  batch6[59]'(by decide), batch10[2]'(by decide), batch17[44]'(by decide), batch21[45]'(by decide), batch22[17]'(by decide), batch27[37]'(by decide),
  batch33[52]'(by decide), batch34[7]'(by decide), batch34[13]'(by decide), batch39[22]'(by decide), batch39[34]'(by decide), batch40[61]'(by decide),
  batch42[57]'(by decide), batch62[37]'(by decide), batch87[54]'(by decide), batch97[54]'(by decide)
]
  ears := #[]
  accepted := localKeys236.contains
  exactCore := true

private def localIndex236 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17918743036439, 3, [0, 3, 7, 9], 21⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨26699799478807, 3, [0, 4, 8], 17⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17901559503383, 2, [0, 3, 4, 5, 9], 26⟩,
  ⟨17901575756311, 3, [0, 3, 4, 6], 29⟩, ⟨17901659640343, 3, [0, 6, 8, 9], 30⟩, ⟨17905853946391, 3, [0, 3, 7, 9], 41⟩, ⟨17918739108375, 3, [0, 4, 7, 9], 31⟩, ⟨17920886327831, 3, [0, 4, 7, 9], 31⟩, ⟨18451314792983, 3, [0, 4, 8], 26⟩,
  ⟨20100582494743, 2, [0, 1, 4, 8, 9], 16⟩, ⟨20100590619159, 3, [0, 6, 8, 9], 20⟩, ⟨20100594811415, 3, [0, 6, 8, 9], 29⟩, ⟨26697656451607, 3, [0, 4, 5, 8], 20⟩, ⟨26697685551639, 3, [0, 3, 6, 8], 20⟩, ⟨31095702700567, 3, [0, 3, 8], 17⟩,
  ⟨17901563181591, 3, [0, 3, 4, 6], 39⟩, ⟨17918747232791, 3, [0, 7, 8, 9], 29⟩, ⟨27797163624983, 3, [0, 3, 8], 26⟩, ⟨26697660389911, 3, [0, 6, 8, 9], 30⟩
]

private theorem localIndexSound236 : checkSeedIndex localPlan236 localIndex236 = true :=
  index_of_summary_map localPlan236 (by decide +kernel)

private def localTags236 : Array Nat :=
  #[
  3831295851486814617343983044943342565509482891107762189, 4118643150061572999501976578108209432374515221337341993, 3927078284404074089276327643341813699046032338809258031, 4501768496800599021503929708366077710161900556325158954,
  3735507572652208844844454173945513444899261526229848068, 4022860807975251783721292653689560883690800012488933416, 3831295851488200608583384823225691654573600064033194027, 4118643150061572999434476718947256359608969515995103273,
  2969248114243986279184463840828281143016239681339916335, 4501768587564634000105566885353886226400433867881250848, 393378454547941319259801863665903352642526177319006834704, 392702051038421301708248815282453002341877204146668572674,
  392516422883157759789225973186011629104523025158372921357, 4124591461857930636328507791966176568128075656033472520, 393665801755706054841423491445344742545722535837311172655, 4501768587297025057723199407655457607128653530075893771,
  393378456009175347648322413441151806568365365514340274180, 3160818821779622307883271846162133201344287729466740738, 393474238351596181403220587566407586353858625818287603746, 3262552580151815612164830125640184041773941535663587369,
  3933023763628066856201638759209819848687246777300549671, 3070989175997340343272434597511854271157735243352047658, 393755641722766604041476214993941938002735769042620121121, 393186889682241988417466724894443214216947369471688380428,
  393474222275078170763231372060430543370831574143408209954, 393091105787912293957012239891556199317962685470690902057, 4501768496800599000376152045404177440928872420400041984, 4501768587542333254907036262212425550628843517832269839,
  392702051038419920842372696095328944553712240796854128655, 392702051038421301708248815282453002343022261793790558251, 4118643150060188369397556847851211905023518596779413516, 4124590000356293305425589593199329201182894846014062639,
  4501768496800599000376152045404252428090560090672988207, 4501768587297025057723199407655532649626615316522668036, 1399942951447156564485803784050155694329860
]

private theorem localCoverage236 :
    indexedCliqueCoverage localPlan236 localIndex236 17901571562007 34976332282391 localTags236 = true := by decide +kernel

theorem localCovered236 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901571562007 x) (upper : packedSubset x 34976332282391)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan236 localIndex236 localIndexSound236
    localCoverage236 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows236 kept (equal rfl ▸ correct) noClique

private def localKeys237 : List Nat := [17901571562039, 17901571824183, 17901605116471, 17901605378615, 17903719045687, 17903719307831, 17903752600119, 17903752862263, 17910161496631, 17910161758775, 17910195051063, 17910195313207, 17912308980279, 17912309242423, 17912342534711, 17912342796855, 19001083189815, 19001083451959, 19001116744247, 19001117006391, 19003230673463, 19003230935607, 19003264227895, 19003264490039, 19009673124407, 19009673386551, 19009706678839, 19009706940983, 19011820608055, 19011820870199, 19011854162487, 19011854424631, 22299618073143, 22299618335287, 22299651627575, 22299651889719, 22301765556791, 22301765818935, 22301799111223, 22301799373367, 22308208007735, 22308208269879, 22308241562167, 22308241824311, 22310355491383, 22310355753527, 22310389045815, 22310389307959, 23399129700919, 23399129963063, 23399163255351, 23399163517495, 23401277184567, 23401277446711, 23401310738999, 23401311001143, 23407719635511, 23407719897655, 23407753189943, 23407753452087, 23409867119159, 23409867381303, 23409900673591, 23409900935735]

private def localRows237 : List LiftReceipt := [liftRows119[9]'(by decide), liftRows120[9]'(by decide), liftRows119[25]'(by decide), liftRows120[25]'(by decide), liftRows119[17]'(by decide), liftRows120[17]'(by decide), liftRows120[1]'(by decide), liftRows121[1]'(by decide), liftRows119[13]'(by decide), liftRows120[13]'(by decide), liftRows119[29]'(by decide), liftRows120[29]'(by decide), liftRows119[21]'(by decide), liftRows120[21]'(by decide), liftRows120[5]'(by decide), liftRows121[5]'(by decide), liftRows119[11]'(by decide), liftRows120[11]'(by decide), liftRows119[27]'(by decide), liftRows120[27]'(by decide), liftRows119[19]'(by decide), liftRows120[19]'(by decide), liftRows120[3]'(by decide), liftRows121[3]'(by decide), liftRows119[15]'(by decide), liftRows120[15]'(by decide), liftRows119[31]'(by decide), liftRows120[31]'(by decide), liftRows119[23]'(by decide), liftRows120[23]'(by decide), liftRows120[7]'(by decide), liftRows121[7]'(by decide), liftRows119[10]'(by decide), liftRows120[10]'(by decide), liftRows119[26]'(by decide), liftRows120[26]'(by decide), liftRows119[18]'(by decide), liftRows120[18]'(by decide), liftRows120[2]'(by decide), liftRows121[2]'(by decide), liftRows119[14]'(by decide), liftRows120[14]'(by decide), liftRows119[30]'(by decide), liftRows120[30]'(by decide), liftRows119[22]'(by decide), liftRows120[22]'(by decide), liftRows120[6]'(by decide), liftRows121[6]'(by decide), liftRows119[12]'(by decide), liftRows120[12]'(by decide), liftRows119[28]'(by decide), liftRows120[28]'(by decide), liftRows119[20]'(by decide), liftRows120[20]'(by decide), liftRows120[4]'(by decide), liftRows121[4]'(by decide), liftRows119[16]'(by decide), liftRows120[16]'(by decide), liftRows120[0]'(by decide), liftRows121[0]'(by decide), liftRows119[24]'(by decide), liftRows120[24]'(by decide), liftRows120[8]'(by decide), liftRows121[8]'(by decide)]

private theorem alignedRows237 :
    localRows237.map (fun row => row.record.core) = localKeys237 := by rfl

private def localPlan237 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[34]'(by decide), batch1[0]'(by decide), batch1[33]'(by decide), batch1[52]'(by decide), batch3[22]'(by decide), batch6[59]'(by decide),
  batch9[32]'(by decide), batch17[44]'(by decide), batch21[25]'(by decide), batch21[45]'(by decide), batch27[31]'(by decide), batch33[52]'(by decide),
  batch33[57]'(by decide), batch34[13]'(by decide), batch38[61]'(by decide)
]
  ears := #[]
  accepted := localKeys237.contains
  exactCore := true

private def localIndex237 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17901558983223, 3, [0, 1, 4, 9], 35⟩, ⟨17901559499319, 2, [0, 3, 4, 5, 9], 26⟩, ⟨17901575756311, 3, [0, 3, 4, 6], 29⟩,
  ⟨17901630276151, 3, [0, 6, 8, 9], 30⟩, ⟨17905853946391, 3, [0, 3, 7, 9], 41⟩, ⟨17918738844215, 3, [0, 3, 6, 7], 25⟩, ⟨17918739108375, 3, [0, 4, 7, 9], 31⟩, ⟨18451314788919, 2, [0, 1, 4, 8, 9], 18⟩, ⟨20100582494743, 2, [0, 1, 4, 8, 9], 16⟩,
  ⟨20100586422839, 3, [6, 8, 9], 20⟩, ⟨20100594811415, 3, [0, 6, 8, 9], 29⟩, ⟨26697651999287, 3, [0, 8, 9], 24⟩
]

private theorem localIndexSound237 : checkSeedIndex localPlan237 localIndex237 = true :=
  index_of_summary_map localPlan237 (by decide +kernel)

private def localTags237 : Array Nat :=
  #[
  3831295851486814617343983044943342565509482891107762189, 4118643150061572659204032766594141356987107784614608937, 3927078284404074089312673642122185941681329148137439279, 4501768496800599021498737253051217854004131922954616874,
  3735507572652208844839261005575982034542839921789046786, 4022860807952948656546193583992079105811660549527240744, 3831295851488199928013458684482976345278166903349510187, 4118643150061572999424092125230186667458420375917559849,
  2969248200949283270778775021234249191463960422027231279, 4501768587520032509708505639070814789855137144869290016, 393282673576592599715757405571967061853476034213770432526, 392510489095813064920389288062182286767175646892859199489,
  392420640450329702978912393828109021567602741823912087565, 4124588538854655974522671384596511135562036344168386567, 393570017861398662125959873755061113133923264337651040303, 4501768587252423567326138161372386170583356807063867402,
  393282673576324990773375037143530683063032202753171329026, 3160818821779622307883271846162133182897262176485445633, 393378455918790426018665080376667324485970904470889365538, 3262551118627877195775822081016817297768391516418080809,
  3933022302081828034901659150785590667330255211268145191, 3070987714473401926883426394432162517069691160774770730, 393659860751462485647546451383806580215384990415715434529, 393091107249413931947435512457480279069221308198170464267,
  393378438380770778047767754370146913959032302643748208674, 392995323355084237486970642860877403403905689686270148649, 4501768496800599000376152045404177440928872420400041984, 4501768587520032509708505639070889813909169607640027150,
  392510489095811684735077902716935155905759616927309434894, 392510489095813064920389288062182286768320423056414539819, 4118643150060188369397556847851211905023237117507670027, 4124588538854655974522671389513287540633516487197196335,
  4501768496800599000376152045404252409643534537691365423, 4501768587252423567326138161372461194634011569847734274, 1394838710750966400836492827296836130377730
]

private theorem localCoverage237 :
    indexedCliqueCoverage localPlan237 localIndex237 17901571562039 34976332282423 localTags237 = true := by decide +kernel

theorem localCovered237 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901571562039 x) (upper : packedSubset x 34976332282423)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan237 localIndex237 localIndexSound237
    localCoverage237 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows237 kept (equal rfl ▸ correct) noClique

private def localKeys238 : List Nat := []

private def localRows238 : List LiftReceipt := []

private theorem alignedRows238 :
    localRows238.map (fun row => row.record.core) = localKeys238 := by rfl

private def localPlan238 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch4[27]'(by decide)
]
  ears := #[]
  accepted := localKeys238.contains
  exactCore := true

private def localIndex238 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901563173391, 3, [4, 6, 8, 9], 44⟩
]

private theorem localIndexSound238 : checkSeedIndex localPlan238 localIndex238 = true :=
  index_of_summary_map localPlan238 (by decide +kernel)

private def localTags238 : Array Nat :=
  #[
  4096
]

private theorem localCoverage238 :
    indexedCliqueCoverage localPlan238 localIndex238 17901571561999 34976332282431 localTags238 = true := by decide +kernel

theorem localCovered238 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901571561999 x) (upper : packedSubset x 34976332282431)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan238 localIndex238 localIndexSound238
    localCoverage238 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows238 kept (equal rfl ▸ correct) noClique

private def localKeys239 : List Nat := []

private def localRows239 : List LiftReceipt := []

private theorem alignedRows239 :
    localRows239.map (fun row => row.record.core) = localKeys239 := by rfl

private def localPlan239 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch1[0]'(by decide), batch1[52]'(by decide), batch1[56]'(by decide), batch3[22]'(by decide), batch3[25]'(by decide), batch4[16]'(by decide),
  batch6[55]'(by decide), batch9[32]'(by decide), batch10[2]'(by decide), batch15[20]'(by decide), batch15[28]'(by decide), batch17[43]'(by decide),
  batch27[37]'(by decide), batch34[5]'(by decide), batch36[61]'(by decide), batch42[46]'(by decide), batch43[30]'(by decide), batch47[2]'(by decide),
  batch47[43]'(by decide), batch60[12]'(by decide), batch60[28]'(by decide), batch62[8]'(by decide), batch75[35]'(by decide), batch89[53]'(by decide)
]
  ears := #[]
  accepted := localKeys239.contains
  exactCore := true

private def localIndex239 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨17901558983223, 3, [0, 1, 4, 9], 35⟩, ⟨17901558983447, 3, [0, 1, 4, 9], 38⟩, ⟨17901559499319, 2, [0, 3, 4, 5, 9], 26⟩, ⟨17901559499543, 3, [0, 3, 4, 5], 37⟩, ⟨17901563169551, 2, [1, 6, 8, 9], 31⟩,
  ⟨17901575752471, 3, [0, 6, 8, 9], 30⟩, ⟨17901630276151, 3, [0, 6, 8, 9], 30⟩, ⟨17901659640343, 3, [0, 6, 8, 9], 30⟩, ⟨17903706456887, 3, [0, 3, 4, 9], 29⟩, ⟨17903706458903, 3, [0, 4, 7, 9], 32⟩, ⟨17905853944599, 3, [0, 3, 7, 9], 29⟩,
  ⟨18451314792983, 3, [0, 4, 8], 26⟩, ⟨20100590617367, 3, [6, 8, 9], 21⟩, ⟨22299609678615, 3, [0, 3, 9], 23⟩, ⟨17901563169591, 3, [0, 3, 8, 9], 24⟩, ⟨17901563433751, 3, [0, 5, 8, 9], 32⟩, ⟨17901592533783, 3, [0, 3, 8, 9], 18⟩,
  ⟨17901626088215, 3, [0, 3, 4, 9], 31⟩, ⟨17910153102135, 3, [0, 3, 8, 9], 28⟩, ⟨17910161490711, 3, [0, 3, 8, 9], 22⟩, ⟨17918738848535, 3, [0, 3, 7, 9], 37⟩, ⟨19001074797335, 3, [0, 3, 9], 23⟩, ⟨17901571562263, 3, [0, 3, 8, 9], 18⟩
]

private theorem localIndexSound239 : checkSeedIndex localPlan239 localIndex239 = true :=
  index_of_summary_map localPlan239 (by decide +kernel)

private def localTags239 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 394234527670619143947080082365557567004696121022473175073, 3927078284404074068174510350563953651095458499477049365, 392324862402183583597266037071643226776794718196194148394,
  2394559359065967566777465076081979095607044413458092043, 393755621261496984859485769296088973649089056274212913178, 1395519259908789215573352610170599228772371
]

private theorem localCoverage239 :
    indexedCliqueCoverage localPlan239 localIndex239 17901571562247 34976332282687 localTags239 = true := by decide +kernel

theorem localCovered239 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901571562247 x) (upper : packedSubset x 34976332282687)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan239 localIndex239 localIndexSound239
    localCoverage239 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows239 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8

namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys240 : List Nat := []

private def localRows240 : List LiftReceipt := []

private theorem alignedRows240 :
    localRows240.map (fun row => row.record.core) = localKeys240 := by rfl

private def localPlan240 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch4[15]'(by decide), batch89[52]'(by decide)
]
  ears := #[]
  accepted := localKeys240.contains
  exactCore := true

private def localIndex240 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901563169423, 3, [6, 8, 9], 43⟩, ⟨17901571562135, 3, [0, 3, 8, 9], 32⟩
]

private theorem localIndexSound240 : checkSeedIndex localPlan240 localIndex240 = true :=
  index_of_summary_map localPlan240 (by decide +kernel)

private def localTags240 : Array Nat :=
  #[
  8086224412188427373495221157896
]

private theorem localCoverage240 :
    indexedCliqueCoverage localPlan240 localIndex240 17901571562119 34976332282815 localTags240 = true := by decide +kernel

theorem localCovered240 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901571562119 x) (upper : packedSubset x 34976332282815)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan240 localIndex240 localIndexSound240
    localCoverage240 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows240 kept (equal rfl ▸ correct) noClique

private def localKeys241 : List Nat := []

private def localRows241 : List LiftReceipt := []

private theorem alignedRows241 :
    localRows241.map (fun row => row.record.core) = localKeys241 := by rfl

private def localPlan241 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch4[13]'(by decide), batch4[22]'(by decide)
]
  ears := #[]
  accepted := localKeys241.contains
  exactCore := true

private def localIndex241 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩, ⟨17901563171415, 3, [0, 3, 8, 9], 36⟩
]

private theorem localIndexSound241 : checkSeedIndex localPlan241 localIndex241 = true :=
  index_of_summary_map localPlan241 (by decide +kernel)

private def localTags241 : Array Nat :=
  #[
  392324846234901528089270497209585519353093863668189757447, 8086224412188427373495221157896
]

private theorem localCoverage241 :
    indexedCliqueCoverage localPlan241 localIndex241 17901571562055 34976332282879 localTags241 = true := by decide +kernel

theorem localCovered241 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901571562055 x) (upper : packedSubset x 34976332282879)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan241 localIndex241 localIndexSound241
    localCoverage241 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows241 kept (equal rfl ▸ correct) noClique

private def localKeys242 : List Nat := []

private def localRows242 : List LiftReceipt := []

private theorem alignedRows242 :
    localRows242.map (fun row => row.record.core) = localKeys242 := by rfl

private def localPlan242 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch4[5]'(by decide), batch4[11]'(by decide), batch4[13]'(by decide), batch4[15]'(by decide), batch4[16]'(by decide), batch4[17]'(by decide),
  batch4[22]'(by decide), batch4[23]'(by decide), batch4[25]'(by decide), batch4[26]'(by decide), batch4[35]'(by decide), batch5[18]'(by decide),
  batch6[37]'(by decide), batch6[39]'(by decide), batch6[40]'(by decide), batch42[42]'(by decide), batch45[33]'(by decide), batch45[34]'(by decide)
]
  ears := #[]
  accepted := localKeys242.contains
  exactCore := true

private def localIndex242 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901563168303, 2, [1, 4, 6, 8, 9], 29⟩, ⟨17901563168535, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩, ⟨17901563169423, 3, [6, 8, 9], 43⟩, ⟨17901563169551, 2, [1, 6, 8, 9], 31⟩, ⟨17901563170319, 3, [4, 6, 8, 9], 38⟩,
  ⟨17901563171415, 3, [0, 3, 8, 9], 36⟩, ⟨17901563171471, 3, [6, 8, 9], 37⟩, ⟨17901563172367, 3, [4, 6, 8, 9], 36⟩, ⟨17901563172375, 3, [3, 4, 6, 8], 35⟩, ⟨17901563176463, 2, [0, 1, 3, 4, 8], 28⟩, ⟨17901563430415, 3, [1, 4, 8, 9], 35⟩,
  ⟨17901571555983, 3, [1, 6, 8, 9], 35⟩, ⟨17901571556879, 3, [1, 3, 4, 8], 27⟩, ⟨17901571556887, 3, [4, 6, 8, 9], 36⟩, ⟨17901563168591, 3, [1, 2, 6, 9], 34⟩, ⟨17901571556943, 3, [1, 6, 8, 9], 35⟩, ⟨17901571557135, 3, [1, 6, 8, 9], 39⟩
]

private theorem localIndexSound242 : checkSeedIndex localPlan242 localIndex242 = true :=
  index_of_summary_map localPlan242 (by decide +kernel)

private def localTags242 : Array Nat :=
  #[
  1245159934552322893491761500043646188836981862937919499, 772259018033455164271356073420661273084233845369012242, 766258092557261158159521862091478401406738417081122819, 287354697605210456421048489216446726413823476687437827,
  393180954432569131445780408707607709221087516939969757188, 392995324726043453112025295778722620247088503828869484552, 393091101312842659172963937851912047451075200080737992707, 766258001078214300603934790301587653590975121029857381,
  287354697359902259237211634659553622500506689316585475, 287354606082952863250102859739331312638519264829898756, 127152851616061620901291333255544777318849896644612
]

private theorem localCoverage242 :
    indexedCliqueCoverage localPlan242 localIndex242 17901571556871 34976332283903 localTags242 = true := by decide +kernel

theorem localCovered242 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901571556871 x) (upper : packedSubset x 34976332283903)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan242 localIndex242 localIndexSound242
    localCoverage242 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows242 kept (equal rfl ▸ correct) noClique

private def localKeys243 : List Nat := [17901571686935, 17901571686967, 17901571687191, 17901571691031, 17901605241367, 17901605241623]

private def localRows243 : List LiftReceipt := [liftRows121[9]'(by decide), liftRows121[11]'(by decide), liftRows121[12]'(by decide), liftRows121[14]'(by decide), liftRows121[10]'(by decide), liftRows121[13]'(by decide)]

private theorem alignedRows243 :
    localRows243.map (fun row => row.record.core) = localKeys243 := by rfl

private def localPlan243 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[23]'(by decide), batch0[34]'(by decide), batch0[52]'(by decide), batch0[60]'(by decide), batch0[61]'(by decide), batch1[0]'(by decide),
  batch1[11]'(by decide), batch1[20]'(by decide), batch1[23]'(by decide), batch3[28]'(by decide), batch3[54]'(by decide), batch4[19]'(by decide),
  batch4[22]'(by decide), batch4[23]'(by decide), batch4[28]'(by decide), batch4[34]'(by decide), batch5[2]'(by decide), batch5[3]'(by decide),
  batch5[4]'(by decide), batch5[6]'(by decide), batch5[7]'(by decide), batch5[11]'(by decide), batch5[12]'(by decide), batch5[13]'(by decide),
  batch5[25]'(by decide), batch5[26]'(by decide), batch5[36]'(by decide), batch5[41]'(by decide), batch7[45]'(by decide), batch7[46]'(by decide),
  batch8[21]'(by decide), batch8[44]'(by decide), batch9[16]'(by decide), batch9[18]'(by decide), batch9[32]'(by decide), batch9[42]'(by decide),
  batch9[43]'(by decide), batch10[4]'(by decide), batch15[20]'(by decide), batch16[18]'(by decide), batch16[27]'(by decide), batch16[28]'(by decide),
  batch17[56]'(by decide), batch17[58]'(by decide), batch17[62]'(by decide), batch18[7]'(by decide), batch18[10]'(by decide), batch19[58]'(by decide),
  batch20[11]'(by decide), batch21[38]'(by decide), batch27[34]'(by decide), batch27[58]'(by decide), batch28[5]'(by decide), batch28[7]'(by decide),
  batch28[13]'(by decide), batch28[23]'(by decide), batch30[36]'(by decide), batch30[39]'(by decide), batch30[41]'(by decide), batch30[60]'(by decide),
  batch30[61]'(by decide), batch33[41]'(by decide), batch33[62]'(by decide), batch34[5]'(by decide), batch36[61]'(by decide), batch37[1]'(by decide),
  batch39[14]'(by decide), batch39[20]'(by decide), batch42[34]'(by decide), batch42[55]'(by decide), batch43[11]'(by decide), batch43[12]'(by decide),
  batch43[13]'(by decide), batch43[16]'(by decide), batch43[19]'(by decide), batch43[22]'(by decide), batch43[29]'(by decide), batch43[30]'(by decide),
  batch43[37]'(by decide), batch43[38]'(by decide), batch43[45]'(by decide), batch43[51]'(by decide), batch45[50]'(by decide), batch45[51]'(by decide),
  batch45[52]'(by decide), batch45[53]'(by decide), batch45[57]'(by decide), batch45[60]'(by decide), batch47[12]'(by decide), batch60[15]'(by decide),
  batch62[38]'(by decide), batch89[8]'(by decide), batch89[60]'(by decide), batch99[12]'(by decide)
]
  ears := #[]
  accepted := localKeys243.contains
  exactCore := true

private def localIndex243 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901563298319, 3, [5, 6, 9], 15⟩, ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17905858134543, 3, [3, 8, 9], 24⟩, ⟨17918743036431, 3, [8, 9], 22⟩, ⟨17918743036439, 3, [0, 3, 7, 9], 21⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩,
  ⟨18451318981135, 3, [1, 4, 8], 24⟩, ⟨20100586422799, 3, [6, 8, 9], 21⟩, ⟨22299609678351, 3, [2, 3, 8], 24⟩, ⟨17901559501367, 2, [0, 3, 4, 5, 9], 26⟩, ⟨17901559763479, 2, [0, 3, 4, 5, 9], 26⟩, ⟨17901563171359, 2, [1, 4, 6, 8, 9], 30⟩,
  ⟨17901563171415, 3, [0, 3, 8, 9], 36⟩, ⟨17901563171471, 3, [6, 8, 9], 37⟩, ⟨17901563175455, 3, [1, 3, 4, 8], 31⟩, ⟨17901563175703, 2, [0, 3, 4, 8, 9], 28⟩, ⟨17901563298335, 3, [0, 3, 4, 9], 26⟩, ⟨17901563298351, 3, [5, 8, 9], 32⟩,
  ⟨17901563298383, 3, [1, 8, 9], 35⟩, ⟨17901563298447, 3, [5, 8, 9], 33⟩, ⟨17901563298575, 3, [1, 5, 8, 9], 39⟩, ⟨17901563302415, 3, [4, 5, 6, 9], 31⟩, ⟨17901563306511, 2, [1, 3, 4, 8, 9], 28⟩, ⟨17901563429407, 3, [4, 8, 9], 32⟩,
  ⟨17901563560463, 3, [5, 8, 9], 30⟩, ⟨17901563691551, 2, [1, 5, 8, 9], 26⟩, ⟨17901563695639, 3, [0, 3, 5, 9], 31⟩, ⟨17901563822607, 2, [1, 3, 5, 8, 9], 26⟩, ⟨17901580075535, 2, [1, 6, 8, 9], 25⟩, ⟨17901580075543, 2, [0, 3, 4, 8, 9], 25⟩,
  ⟨17901592662551, 3, [0, 5, 8, 9], 28⟩, ⟨17901596852751, 3, [5, 8, 9], 28⟩, ⟨17901626212919, 3, [0, 8, 9], 26⟩, ⟨17901626213143, 3, [0, 8, 9], 26⟩, ⟨17901630276151, 3, [0, 6, 8, 9], 30⟩, ⟨17901630407183, 2, [4, 5, 6, 8, 9], 23⟩,
  ⟨17901630407191, 3, [0, 3, 8, 9], 24⟩, ⟨17901659767319, 3, [5, 6, 8, 9], 34⟩, ⟨17903706456887, 3, [0, 3, 4, 9], 29⟩, ⟨17903710651159, 3, [0, 6, 7, 9], 33⟩, ⟨17903710781967, 2, [0, 1, 8, 9], 22⟩, ⟨17903710781975, 3, [0, 5, 6, 9], 40⟩,
  ⟨17905854202423, 3, [0, 5, 7, 9], 39⟩, ⟨17905854202647, 3, [0, 5, 7, 9], 37⟩, ⟨17905854333463, 3, [0, 5, 7, 9], 33⟩, ⟨17905858134807, 3, [0, 3, 5, 9], 41⟩, ⟨17905858265623, 3, [0, 3, 5, 9], 39⟩, ⟨17910149042711, 3, [0, 6, 7, 9], 28⟩,
  ⟨17910153232919, 3, [0, 6, 7, 9], 32⟩, ⟨17918738973463, 3, [0, 5, 7, 9], 27⟩, ⟨18451314790967, 3, [1, 4, 9], 21⟩, ⟨18451314922007, 2, [0, 1, 4, 6, 7], 18⟩, ⟨18451318981175, 2, [0, 2, 6, 8, 9], 18⟩, ⟨18451318981399, 3, [0, 8, 9], 28⟩,
  ⟨18451319112215, 3, [0, 8, 9], 19⟩, ⟨18451323306519, 3, [0, 4, 5], 22⟩, ⟨19001070731831, 3, [0, 3, 5, 7], 27⟩, ⟨19001070732055, 3, [0, 3, 5, 9], 33⟩, ⟨19001070735895, 3, [0, 5, 9], 19⟩, ⟨19001074926095, 2, [3, 5, 8, 9], 17⟩,
  ⟨19001074926103, 3, [0, 3, 5], 23⟩, ⟨20100582359607, 3, [0, 4, 7, 8], 30⟩, ⟨20100586553879, 3, [4, 7, 8], 18⟩, ⟨20100590617367, 3, [6, 8, 9], 21⟩, ⟨22299609678615, 3, [0, 3, 9], 23⟩, ⟨22299609809431, 3, [0, 5, 7, 8], 17⟩,
  ⟨26697656189495, 3, [6, 8, 9], 17⟩, ⟨26697656320535, 3, [0, 3, 8], 17⟩, ⟨17901559759671, 2, [0, 1, 3, 5, 9], 27⟩, ⟨17901563179575, 3, [0, 4, 8, 9], 34⟩, ⟨17901563298519, 3, [3, 5, 8, 9], 33⟩, ⟨17901563298615, 3, [0, 5, 6, 9], 20⟩,
  ⟨17901563298711, 3, [0, 3, 5, 9], 41⟩, ⟨17901563302455, 3, [0, 3, 8, 9], 17⟩, ⟨17901563306551, 2, [0, 3, 4, 8, 9], 29⟩, ⟨17901563310615, 3, [0, 3, 4, 9], 31⟩, ⟨17901563429687, 3, [0, 5, 8, 9], 24⟩, ⟨17901563433751, 3, [0, 5, 8, 9], 32⟩,
  ⟨17901563560503, 3, [0, 5, 8, 9], 24⟩, ⟨17901563564567, 3, [0, 5, 8, 9], 24⟩, ⟨17901563822647, 3, [0, 3, 8, 9], 29⟩, ⟨17901563953943, 3, [0, 3, 5, 9], 39⟩, ⟨17901571686999, 2, [0, 3, 5, 8, 9], 31⟩, ⟨17901571687063, 3, [0, 3, 8, 9], 41⟩,
  ⟨17901571695127, 2, [0, 3, 4, 8, 9], 29⟩, ⟨17901571818263, 3, [0, 5, 8, 9], 20⟩, ⟨17901571949079, 3, [0, 5, 8, 9], 20⟩, ⟨17901572211223, 3, [0, 5, 6, 9], 35⟩, ⟨17901596852791, 3, [0, 5, 8, 9], 20⟩, ⟨17910153232911, 2, [0, 1, 3, 8, 9], 21⟩,
  ⟨17918747234839, 3, [0, 7, 8, 9], 31⟩, ⟨17901563302711, 3, [0, 5, 6, 9], 32⟩, ⟨17901571691287, 3, [0, 5, 6, 9], 28⟩, ⟨22299609813543, 3, [0, 3, 8, 9], 20⟩
]

private theorem localIndexSound243 : checkSeedIndex localPlan243 localIndex243 = true :=
  index_of_summary_map localPlan243 (by decide +kernel)

private def localTags243 : Array Nat :=
  #[
  2298771080231360411963252728277938890506173618462261260, 4501768496800599000376152045404177440928872420400037913, 2969248201618317196532479318671698114319809885929279555, 398263360083673819207895580728145899377820226640947511328,
  2394559359067384864186418240093427178881653164863852604, 2496293118374805780925638059941258480974497344716210202, 392420685757571799012096082756789111779293001570603499551, 3160818821779622307883271846162057882137283924315279389,
  397305537216985498165148750161451121166782504640845381666, 400747640935752028932155863076873496810911574254582501380, 2490341791983227039218333966870066988968279712970641460, 395102494493954707001195379836706851110431249341260627999,
  3065036388862362857052744223633632370134420636578746448, 392612196547957225764205227122881502475108112807166607393, 1245160026186087657666771103575963577517295578975965273, 4405930526064281629703324641482898968843025282275409938,
  3735507572652208823695905100241729135252973076922302469, 396922337333505476059739793143391305498735707193445253160, 4022860717232131899340382847367440085295868352481660973, 395485673916322602812205470868370292556686556606933958699,
  400460298021839674771213673009282738150834401951524261917, 3735507572652208823695905105164550908448324721646309429, 393761677815560417828203697064114492132469254301047652392, 399119364423582022020150119360526217615168005219340648461,
  3735507572652208823695905105202027590410197102306070580, 1825941777607716201466442919305170197955612606495916072, 3065036388863748508191512719458271244777395953184866328, 287354697716718967749043465716097973983936570574241825,
  287354606082958308136626671710719488262407308476022788, 383128269901190112237519013271870762006544637708075012, 1245159935487556992208201850657653875583639649719287854, 3927078284404074068174510350563953649944489787382759442,
  396251931917311595075916834584369414518766112323765207082, 392420685758350925491510572147887966692414821554196447508, 3065036388862362857052744223633632371307063007508238366, 400945205357420655131350712923027691934620464392729395233,
  2969248110027757063384221218877068642812846375420432431, 393378466148344357935339500728811691600372739175021936672, 401040935176635770342676752242619486293486322648059478019, 393570102628471313280793847660833513023523273084571750420,
  394048919794893663694855739281783000504551999000617156615, 5630167090484802083085434945544
]

private theorem localCoverage243 :
    indexedCliqueCoverage localPlan243 localIndex243 17901571686919 34976332411903 localTags243 = true := by decide +kernel

theorem localCovered243 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901571686919 x) (upper : packedSubset x 34976332411903)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan243 localIndex243 localIndexSound243
    localCoverage243 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows243 kept (equal rfl ▸ correct) noClique

private def localKeys244 : List Nat := [17901571688983, 17901571689239, 17901605243415, 17901605243671]

private def localRows244 : List LiftReceipt := [liftRows121[15]'(by decide), liftRows121[17]'(by decide), liftRows121[16]'(by decide), liftRows121[18]'(by decide)]

private theorem alignedRows244 :
    localRows244.map (fun row => row.record.core) = localKeys244 := by rfl

private def localPlan244 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[34]'(by decide), batch0[61]'(by decide), batch1[0]'(by decide), batch1[52]'(by decide), batch1[56]'(by decide), batch3[22]'(by decide),
  batch3[25]'(by decide), batch3[31]'(by decide), batch3[51]'(by decide), batch4[13]'(by decide), batch4[15]'(by decide), batch4[16]'(by decide),
  batch4[22]'(by decide), batch4[27]'(by decide), batch6[23]'(by decide), batch6[55]'(by decide), batch6[59]'(by decide), batch7[17]'(by decide),
  batch8[21]'(by decide), batch9[16]'(by decide), batch9[18]'(by decide), batch9[20]'(by decide), batch9[32]'(by decide), batch10[4]'(by decide),
  batch15[28]'(by decide), batch15[56]'(by decide), batch17[44]'(by decide), batch17[56]'(by decide), batch17[58]'(by decide), batch17[59]'(by decide),
  batch18[7]'(by decide), batch18[8]'(by decide), batch18[10]'(by decide), batch19[58]'(by decide), batch20[11]'(by decide), batch21[38]'(by decide),
  batch27[37]'(by decide), batch28[7]'(by decide), batch28[8]'(by decide), batch28[18]'(by decide), batch30[39]'(by decide), batch30[40]'(by decide),
  batch30[48]'(by decide), batch30[61]'(by decide), batch33[45]'(by decide), batch34[5]'(by decide), batch34[7]'(by decide), batch36[61]'(by decide),
  batch37[1]'(by decide), batch39[20]'(by decide), batch39[34]'(by decide), batch42[45]'(by decide), batch42[57]'(by decide), batch43[13]'(by decide),
  batch43[14]'(by decide), batch43[15]'(by decide), batch43[18]'(by decide), batch43[30]'(by decide), batch43[38]'(by decide), batch44[56]'(by decide),
  batch45[0]'(by decide), batch45[51]'(by decide), batch45[57]'(by decide), batch47[4]'(by decide), batch62[20]'(by decide), batch62[37]'(by decide),
  batch81[59]'(by decide), batch89[7]'(by decide), batch89[10]'(by decide)
]
  ears := #[]
  accepted := localKeys244.contains
  exactCore := true

private def localIndex244 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17918743036439, 3, [0, 3, 7, 9], 21⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨17901558983223, 3, [0, 1, 4, 9], 35⟩, ⟨17901558983447, 3, [0, 1, 4, 9], 38⟩, ⟨17901559499319, 2, [0, 3, 4, 5, 9], 26⟩,
  ⟨17901559499543, 3, [0, 3, 4, 5], 37⟩, ⟨17901559503383, 2, [0, 3, 4, 5, 9], 26⟩, ⟨17901559630359, 3, [0, 3, 5, 7], 33⟩, ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩, ⟨17901563169423, 3, [6, 8, 9], 43⟩, ⟨17901563169551, 2, [1, 6, 8, 9], 31⟩,
  ⟨17901563171415, 3, [0, 3, 8, 9], 36⟩, ⟨17901563173391, 3, [4, 6, 8, 9], 44⟩, ⟨17901567494671, 3, [1, 4, 8, 9], 33⟩, ⟨17901575752471, 3, [0, 6, 8, 9], 30⟩, ⟨17901575756311, 3, [0, 3, 4, 6], 29⟩, ⟨17901575883287, 2, [0, 4, 6, 8, 9], 25⟩,
  ⟨17901592662551, 3, [0, 5, 8, 9], 28⟩, ⟨17901626212919, 3, [0, 8, 9], 26⟩, ⟨17901626213143, 3, [0, 8, 9], 26⟩, ⟨17901626214935, 3, [3, 4, 6, 9], 25⟩, ⟨17901630276151, 3, [0, 6, 8, 9], 30⟩, ⟨17901659767319, 3, [5, 6, 8, 9], 34⟩,
  ⟨17903706458903, 3, [0, 4, 7, 9], 32⟩, ⟨17903706589719, 3, [0, 4, 7, 9], 36⟩, ⟨17905853946391, 3, [0, 3, 7, 9], 41⟩, ⟨17905854202423, 3, [0, 5, 7, 9], 39⟩, ⟨17905854202647, 3, [0, 5, 7, 9], 37⟩, ⟨17905854204439, 3, [0, 4, 5, 7], 35⟩,
  ⟨17905858134807, 3, [0, 3, 5, 9], 41⟩, ⟨17905858136599, 3, [0, 3, 9], 23⟩, ⟨17905858265623, 3, [0, 3, 5, 9], 39⟩, ⟨17910149042711, 3, [0, 6, 7, 9], 28⟩, ⟨17910153232919, 3, [0, 6, 7, 9], 32⟩, ⟨17918738973463, 3, [0, 5, 7, 9], 27⟩,
  ⟨18451314792983, 3, [0, 4, 8], 26⟩, ⟨18451318981399, 3, [0, 8, 9], 28⟩, ⟨18451318983191, 3, [3, 4, 8], 20⟩, ⟨18451323177495, 3, [6, 8, 9], 25⟩, ⟨19001070732055, 3, [0, 3, 5, 9], 33⟩, ⟨19001070733847, 3, [0, 3, 8], 19⟩,
  ⟨19001070993943, 3, [0, 5, 7], 21⟩, ⟨19001074926103, 3, [0, 3, 5], 23⟩, ⟨20100582361623, 3, [4, 7, 8], 18⟩, ⟨20100590617367, 3, [6, 8, 9], 21⟩, ⟨20100590619159, 3, [0, 6, 8, 9], 20⟩, ⟨22299609678615, 3, [0, 3, 9], 23⟩,
  ⟨22299609809431, 3, [0, 5, 7, 8], 17⟩, ⟨26697656320535, 3, [0, 3, 8], 17⟩, ⟨26697685551639, 3, [0, 3, 6, 8], 20⟩, ⟨17901563169495, 3, [0, 2, 3, 9], 33⟩, ⟨17901563181591, 3, [0, 3, 4, 6], 39⟩, ⟨17901563298711, 3, [0, 3, 5, 9], 41⟩,
  ⟨17901563300407, 3, [0, 3, 8, 9], 24⟩, ⟨17901563300439, 3, [3, 5, 8, 9], 33⟩, ⟨17901563304471, 3, [0, 3, 4, 9], 20⟩, ⟨17901563433751, 3, [0, 5, 8, 9], 32⟩, ⟨17901563564567, 3, [0, 5, 8, 9], 24⟩, ⟨17901567502871, 3, [4, 5, 6, 9], 30⟩,
  ⟨17901567626007, 3, [0, 4, 5, 9], 20⟩, ⟨17901571687063, 3, [0, 3, 8, 9], 41⟩, ⟨17901571949079, 3, [0, 5, 8, 9], 20⟩, ⟨17901592660535, 3, [0, 5, 8, 9], 32⟩, ⟨17918738979351, 3, [0, 3, 7, 9], 25⟩, ⟨17918747232791, 3, [0, 7, 8, 9], 29⟩,
  ⟨22299639169559, 3, [3, 5, 8, 9], 33⟩, ⟨17901563300663, 3, [0, 3, 8, 9], 32⟩, ⟨17901563304727, 3, [0, 4, 5, 9], 28⟩
]

private theorem localIndexSound244 : checkSeedIndex localPlan244 localIndex244 = true :=
  index_of_summary_map localPlan244 (by decide +kernel)

private def localTags244 : Array Nat :=
  #[
  2298771080231360411963252728277938890506173618462261260, 4501768496800599000376152045404177440928872420400037913, 2969248201283800573958763674457322239495584631749611569, 396730866003908154266866600688132779981576836667588804640,
  2394559359067357981817122814438777369672382032615247915, 394719411530627982661790054920613846630289706619062124570, 392516463805828045656407475351742939656541301312449024000, 2394559359065967566777469592077571241923354393445208098,
  2490341791983227038828910751779481040230214299549630490, 293349777053934260056020732080198432850381923734781983, 3160818821779622307883271846162057882137265992555692036, 395868799263040712017643744970788376943821296225357332514,
  3831295851486814617343983044943418032292427581190443043, 395198323693943126210287566613157641374220706546377687081, 3256601254607680139049144342970379948130796488600522776, 2969248200815484584491676777012107668929642031072411687,
  395581400811887730938805406092555734676450366305368866848, 4405930526062884770571540784528540112784239680833458204, 4405930526062884749283119148589646066753080453992419389, 397203755227342089698971394335898251343321010621643296823,
  1819864762097626364784643439009141756063592405929496585, 395485710453662832079159149851486930173777706336963330072, 3065036388862362857052744228572169957620720798237528090, 2298771080231360433475260046809393228618107962445664314,
  1825832164695001251565730472760933732548120057491357721, 398359046056436266126376261263378022961415494295172481048, 2298771080231360411963252728277938891660520073227210769, 383128269901187729851085297234402270706234874311675972,
  293342469745074445994863847555331682015600514749497390, 149164712964672268021959473847167134880696628019204
]

private theorem localCoverage244 :
    indexedCliqueCoverage localPlan244 localIndex244 17901571688967 34976332413951 localTags244 = true := by decide +kernel

theorem localCovered244 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901571688967 x) (upper : packedSubset x 34976332413951)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan244 localIndex244 localIndexSound244
    localCoverage244 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows244 kept (equal rfl ▸ correct) noClique

private def localKeys245 : List Nat := []

private def localRows245 : List LiftReceipt := []

private theorem alignedRows245 :
    localRows245.map (fun row => row.record.core) = localKeys245 := by rfl

private def localPlan245 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch4[11]'(by decide), batch4[13]'(by decide), batch4[15]'(by decide), batch4[16]'(by decide), batch4[17]'(by decide), batch4[22]'(by decide),
  batch4[23]'(by decide), batch4[25]'(by decide), batch4[26]'(by decide), batch5[4]'(by decide), batch5[6]'(by decide), batch5[7]'(by decide),
  batch5[8]'(by decide), batch5[9]'(by decide)
]
  ears := #[]
  accepted := localKeys245.contains
  exactCore := true

private def localIndex245 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901563168535, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩, ⟨17901563169423, 3, [6, 8, 9], 43⟩, ⟨17901563169551, 2, [1, 6, 8, 9], 31⟩, ⟨17901563170319, 3, [4, 6, 8, 9], 38⟩, ⟨17901563171415, 3, [0, 3, 8, 9], 36⟩,
  ⟨17901563171471, 3, [6, 8, 9], 37⟩, ⟨17901563172367, 3, [4, 6, 8, 9], 36⟩, ⟨17901563172375, 3, [3, 4, 6, 8], 35⟩, ⟨17901563298383, 3, [1, 8, 9], 35⟩, ⟨17901563298447, 3, [5, 8, 9], 33⟩, ⟨17901563298575, 3, [1, 5, 8, 9], 39⟩,
  ⟨17901563299343, 3, [4, 8, 9], 32⟩, ⟨17901563299351, 2, [3, 4, 6, 8, 9], 30⟩
]

private theorem localIndexSound245 : checkSeedIndex localPlan245 localIndex245 = true :=
  index_of_summary_map localPlan245 (by decide +kernel)

private def localTags245 : Array Nat :=
  #[
  383128361334243703346665341826056168059669983619973131, 4405930526064279247721241196771975679404312421929582638, 4405930526064278907438874275833512216029687380796182528, 766258001078234398053540217709953003794477977172512768,
  287354697426804154550436583145697350835643639625154563, 287354606082953884092011325696186875134655462965641220, 9679873272887626494341270415805728990042904428557500420, 4405930526064277206027039671141194899156650221686358028,
  392318925690832068984190657650214094614001774718896771072, 392318925690832068984185465353355559786373244222299377666, 373668646913
]

private theorem localCoverage245 :
    indexedCliqueCoverage localPlan245 localIndex245 17901571687943 34976332414975 localTags245 = true := by decide +kernel

theorem localCovered245 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901571687943 x) (upper : packedSubset x 34976332414975)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan245 localIndex245 localIndexSound245
    localCoverage245 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows245 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8
end

section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys246 : List Nat := [17901571621399, 22299618132503]

private def localRows246 : List LiftReceipt := [liftRows121[19]'(by decide), liftRows121[20]'(by decide)]

private theorem alignedRows246 :
    localRows246.map (fun row => row.record.core) = localKeys246 := by rfl

private def localPlan246 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[22]'(by decide), batch0[34]'(by decide), batch0[61]'(by decide), batch1[56]'(by decide), batch2[2]'(by decide), batch2[3]'(by decide),
  batch2[7]'(by decide), batch2[18]'(by decide), batch2[19]'(by decide), batch2[20]'(by decide), batch2[21]'(by decide), batch2[26]'(by decide),
  batch2[34]'(by decide), batch3[25]'(by decide), batch3[31]'(by decide), batch4[13]'(by decide), batch4[15]'(by decide), batch4[16]'(by decide),
  batch4[23]'(by decide), batch4[27]'(by decide), batch4[55]'(by decide), batch4[56]'(by decide), batch4[57]'(by decide), batch4[58]'(by decide),
  batch4[59]'(by decide), batch4[60]'(by decide), batch4[63]'(by decide), batch5[0]'(by decide), batch5[1]'(by decide), batch5[16]'(by decide),
  batch5[24]'(by decide), batch5[34]'(by decide), batch5[36]'(by decide), batch5[40]'(by decide), batch6[14]'(by decide), batch6[59]'(by decide),
  batch7[11]'(by decide), batch7[22]'(by decide), batch7[40]'(by decide), batch7[52]'(by decide), batch7[53]'(by decide), batch8[8]'(by decide),
  batch8[14]'(by decide), batch8[16]'(by decide), batch8[26]'(by decide), batch8[43]'(by decide), batch9[7]'(by decide), batch9[8]'(by decide),
  batch9[50]'(by decide), batch15[39]'(by decide), batch15[47]'(by decide), batch16[26]'(by decide), batch17[44]'(by decide), batch17[53]'(by decide),
  batch17[59]'(by decide), batch18[8]'(by decide), batch18[11]'(by decide), batch18[21]'(by decide), batch20[2]'(by decide), batch20[10]'(by decide),
  batch27[37]'(by decide), batch27[49]'(by decide), batch28[12]'(by decide), batch31[5]'(by decide), batch34[7]'(by decide), batch34[10]'(by decide),
  batch39[25]'(by decide), batch40[61]'(by decide), batch41[10]'(by decide), batch42[57]'(by decide), batch43[0]'(by decide), batch43[4]'(by decide),
  batch43[5]'(by decide), batch43[6]'(by decide), batch43[30]'(by decide), batch43[34]'(by decide), batch43[35]'(by decide), batch43[36]'(by decide),
  batch43[42]'(by decide), batch44[31]'(by decide), batch45[44]'(by decide), batch45[45]'(by decide), batch45[46]'(by decide), batch45[47]'(by decide),
  batch45[48]'(by decide), batch45[49]'(by decide), batch45[56]'(by decide), batch45[59]'(by decide), batch45[61]'(by decide), batch62[16]'(by decide),
  batch62[37]'(by decide), batch89[5]'(by decide), batch89[54]'(by decide), batch89[55]'(by decide), batch89[56]'(by decide), batch89[57]'(by decide),
  batch90[0]'(by decide), batch93[60]'(by decide)
]
  ears := #[]
  accepted := localKeys246.contains
  exactCore := true

private def localIndex246 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901563232783, 3, [1, 5, 9], 25⟩, ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17918743036439, 3, [0, 3, 7, 9], 21⟩, ⟨17901558983447, 3, [0, 1, 4, 9], 38⟩, ⟨17901559038647, 3, [0, 3, 5, 9], 35⟩, ⟨17901559038671, 3, [1, 2, 5, 9], 33⟩,
  ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559040591, 3, [1, 4, 9], 33⟩, ⟨17901559040599, 3, [0, 2, 3, 9], 39⟩, ⟨17901559040655, 3, [4, 5, 9], 33⟩, ⟨17901559040783, 3, [4, 5, 9], 33⟩, ⟨17901559042647, 3, [0, 2, 3, 9], 39⟩,
  ⟨17901559046935, 3, [0, 3, 4, 9], 33⟩, ⟨17901559499543, 3, [0, 3, 4, 5], 37⟩, ⟨17901559503383, 2, [0, 3, 4, 5, 9], 26⟩, ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩, ⟨17901563169423, 3, [6, 8, 9], 43⟩, ⟨17901563169551, 2, [1, 6, 8, 9], 31⟩,
  ⟨17901563171471, 3, [6, 8, 9], 37⟩, ⟨17901563173391, 3, [4, 6, 8, 9], 44⟩, ⟨17901563232799, 2, [1, 2, 5, 9], 30⟩, ⟨17901563232815, 2, [1, 5, 6, 9], 29⟩, ⟨17901563232847, 3, [1, 8, 9], 43⟩, ⟨17901563232855, 3, [0, 3, 5], 31⟩,
  ⟨17901563232911, 3, [5, 8, 9], 43⟩, ⟨17901563233039, 3, [5, 8, 9], 43⟩, ⟨17901563234831, 2, [4, 5, 6, 9], 31⟩, ⟨17901563236879, 2, [4, 5, 6, 9], 31⟩, ⟨17901563240975, 2, [1, 4, 8, 9], 28⟩, ⟨17901563429527, 3, [3, 5, 7, 8], 35⟩,
  ⟨17901563494927, 2, [1, 5, 8, 9], 27⟩, ⟨17901563693591, 3, [0, 3, 4, 5], 31⟩, ⟨17901563695639, 3, [0, 3, 5, 9], 31⟩, ⟨17901563757071, 3, [1, 8, 9], 43⟩, ⟨17901567427159, 3, [0, 3, 8, 9], 41⟩, ⟨17901575756311, 3, [0, 3, 4, 6], 29⟩,
  ⟨17901575819799, 3, [0, 4, 8, 9], 34⟩, ⟨17901576014343, 2, [0, 1, 3, 4, 6], 25⟩, ⟨17901579946519, 3, [3, 4, 6, 8], 31⟩, ⟨17901584204303, 3, [4, 5, 9], 39⟩, ⟨17901584204311, 3, [0, 4, 5, 8], 27⟩, ⟨17901592592951, 3, [0, 3, 9], 27⟩,
  ⟨17901592594967, 3, [0, 3, 5, 6], 28⟩, ⟨17901592597015, 3, [0, 3, 6, 9], 32⟩, ⟨17901592855063, 3, [3, 5, 6, 7], 27⟩, ⟨17901596787223, 3, [0, 3, 5, 6], 28⟩, ⟨17901626147383, 2, [0, 4, 5, 6, 9], 23⟩, ⟨17901626147479, 2, [0, 3, 4, 5, 6], 23⟩,
  ⟨17901634535959, 3, [3, 6, 8, 9], 25⟩, ⟨17903706522167, 3, [0, 5, 7, 9], 31⟩, ⟨17903706524183, 2, [0, 4, 5, 7, 9], 22⟩, ⟨17903710716439, 3, [0, 5, 7, 9], 33⟩, ⟨17905853946391, 3, [0, 3, 7, 9], 41⟩, ⟨17905854009879, 3, [0, 3, 7, 9], 39⟩,
  ⟨17905854204439, 3, [0, 4, 5, 7], 35⟩, ⟨17905858136599, 3, [0, 3, 9], 23⟩, ⟨17905858396695, 2, [3, 5, 7, 8, 9], 21⟩, ⟨17905866523159, 3, [0, 3, 8, 9], 35⟩, ⟨17910149235223, 3, [3, 4, 7, 9], 33⟩, ⟨17910153167383, 3, [0, 3, 6, 9], 21⟩,
  ⟨18451314792983, 3, [0, 4, 8], 26⟩, ⟨18451314854423, 3, [0, 7, 8], 22⟩, ⟨18451319046679, 2, [0, 2, 6, 7, 8], 18⟩, ⟨19001079054871, 3, [0, 3, 8, 9], 36⟩, ⟨20100590619159, 3, [0, 6, 8, 9], 20⟩, ⟨20100590682647, 2, [0, 3, 4, 6, 8], 16⟩,
  ⟨26697664578071, 3, [0, 6, 8], 15⟩, ⟨31095702700567, 3, [0, 3, 8], 17⟩, ⟨17901559040919, 3, [0, 3, 4, 5], 35⟩, ⟨17901563181591, 3, [0, 3, 4, 6], 39⟩, ⟨17901563233079, 3, [0, 3, 8, 9], 39⟩, ⟨17901563236919, 3, [0, 3, 8, 9], 35⟩,
  ⟨17901563241015, 2, [0, 4, 5, 6, 9], 29⟩, ⟨17901563245079, 3, [0, 3, 4], 37⟩, ⟨17901563433751, 3, [0, 5, 8, 9], 32⟩, ⟨17901563494967, 3, [0, 5, 8, 9], 35⟩, ⟨17901563495191, 3, [0, 5, 6, 7], 31⟩, ⟨17901563499031, 3, [0, 3, 8, 9], 35⟩,
  ⟨17901563757111, 3, [0, 5, 6, 9], 41⟩, ⟨17901567435415, 3, [3, 4, 6, 9], 34⟩, ⟨17901571621431, 3, [0, 3, 8, 9], 23⟩, ⟨17901571621527, 3, [0, 3, 8, 9], 24⟩, ⟨17901571621655, 3, [0, 3, 8, 9], 29⟩, ⟨17901571623447, 3, [0, 3, 8, 9], 17⟩,
  ⟨17901571625495, 3, [0, 3, 8, 9], 20⟩, ⟨17901571629591, 2, [0, 3, 4, 8, 9], 29⟩, ⟨17901571883543, 3, [0, 5, 8, 9], 20⟩, ⟨17901572145687, 3, [0, 3, 5, 9], 25⟩, ⟨17901572342295, 3, [0, 5, 8, 9], 31⟩, ⟨17918738913815, 3, [0, 3, 7, 9], 29⟩,
  ⟨17918747232791, 3, [0, 7, 8, 9], 29⟩, ⟨17901563239063, 3, [0, 3, 4, 9], 33⟩, ⟨17901571621783, 3, [0, 3, 8, 9], 37⟩, ⟨17901571623479, 3, [0, 3, 8, 9], 35⟩, ⟨17901571623575, 3, [0, 3, 8, 9], 28⟩, ⟨17901571625623, 3, [0, 3, 8, 9], 32⟩,
  ⟨17901572145815, 3, [0, 3, 5, 9], 33⟩, ⟨17910153167383, 3, [0, 3, 6, 7], 28⟩
]

private theorem localIndexSound246 : checkSeedIndex localPlan246 localIndex246 = true :=
  index_of_summary_map localPlan246 (by decide +kernel)

private def localTags246 : Array Nat :=
  #[
  1819864762097626364784643439009141756063592405925625867, 4118643150060188369397556847851211903877053527262560280, 397209757707138394514197651014281341818592910406156681263, 2490341791983227039010643360245689177964520878986039344,
  396156148021978384074628399591620133475473816520690237471, 396730841159071637298065299414368408718724139978981707864, 392318893538130563965329062510803335106087331875258896425, 400172917108238032819563605021498950263964812912707571751,
  2298771080231360411963252728277938890506191288230350860, 293364392092633495241195718396495907664779594992058393, 293361469511667944916637350015049895824954826779656196, 574789685897720241579887548505452227372727735342202884,
  2490341791983227017628437837893518433516408450903965703, 395773022676308409553451260118122635758630671586800173087, 400172924415924611484307473808892711082482410076668497952, 383128361468076077691936597629274475571375479169224778,
  383128361557250474767237731364486424036956379142684718, 574703367429109144797352405789931344901508955069874222, 2490341791983227017628437837893518433516408450903965703, 392516495959332383287496469616597666673857678867706150943,
  2969248110027757063384222961907524510370237618756980833, 396347647121108952488683198637406352643814440201512615968, 400172924415924611484307473808892711064041858503983173669, 1819864762097626364784643439009141757217376202794405964,
  676476586721849708022592931015782801800808214868987998, 772256095141684228458172781750212097575280498522128392, 4405930526062884749282794308193413077749196367600025603, 3735507572652208823695905100241729135252973076922302469,
  398933844419641743793189232104522082312566725672947159124, 399412655741572596294654470248619783995203409621074251847, 766258003220481018582653989953022961424077093696049155, 287354697605212157832883093908764024838427711958679555,
  1882725056774180569092
]

private theorem localCoverage246 :
    indexedCliqueCoverage localPlan246 localIndex246 17901571621383 34976332348415 localTags246 = true := by decide +kernel

theorem localCovered246 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901571621383 x) (upper : packedSubset x 34976332348415)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan246 localIndex246 localIndexSound246
    localCoverage246 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows246 kept (equal rfl ▸ correct) noClique

private def localKeys247 : List Nat := []

private def localRows247 : List LiftReceipt := []

private theorem alignedRows247 :
    localRows247.map (fun row => row.record.core) = localKeys247 := by rfl

private def localPlan247 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch2[7]'(by decide), batch2[11]'(by decide), batch2[15]'(by decide), batch2[26]'(by decide), batch4[11]'(by decide), batch4[13]'(by decide),
  batch4[15]'(by decide), batch4[16]'(by decide), batch4[17]'(by decide), batch4[23]'(by decide), batch4[25]'(by decide), batch4[26]'(by decide),
  batch4[57]'(by decide), batch4[59]'(by decide), batch4[60]'(by decide), batch4[61]'(by decide), batch4[62]'(by decide), batch6[18]'(by decide)
]
  ears := #[]
  accepted := localKeys247.contains
  exactCore := true

private def localIndex247 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559039575, 3, [0, 4, 9], 33⟩, ⟨17901559039767, 3, [0, 3, 5], 32⟩, ⟨17901559042647, 3, [0, 2, 3, 9], 39⟩, ⟨17901563168535, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩,
  ⟨17901563169423, 3, [6, 8, 9], 43⟩, ⟨17901563169551, 2, [1, 6, 8, 9], 31⟩, ⟨17901563170319, 3, [4, 6, 8, 9], 38⟩, ⟨17901563171471, 3, [6, 8, 9], 37⟩, ⟨17901563172367, 3, [4, 6, 8, 9], 36⟩, ⟨17901563172375, 3, [3, 4, 6, 8], 35⟩,
  ⟨17901563232847, 3, [1, 8, 9], 43⟩, ⟨17901563232911, 3, [5, 8, 9], 43⟩, ⟨17901563233039, 3, [5, 8, 9], 43⟩, ⟨17901563233807, 3, [1, 8, 9], 35⟩, ⟨17901563233815, 3, [0, 2, 4, 9], 31⟩, ⟨17901567428119, 2, [0, 3, 4, 8, 9], 30⟩
]

private theorem localIndexSound247 : checkSeedIndex localPlan247 localIndex247 = true :=
  index_of_summary_map localPlan247 (by decide +kernel)

private def localTags247 : Array Nat :=
  #[
  383128361401146959789357974066053713001437363442548747, 4405930526064280268589111147021505380042256715436130350, 4405930526064279928223667476346484674611143720150306820, 766258001078234398069116157547607315508018343632965632,
  287354697493707751275496136324158414493095097274728451, 287354606082954904959881275945716575773444181402189828, 9679877657347936996652963780577155702347511081093431300, 4405930526064278567177276542329188063169201934076084236,
  392702049576048541198801013911348461277477931858935615492, 392318925690832068984206233590051748925715315085088854022, 373668646917
]

private theorem localCoverage247 :
    indexedCliqueCoverage localPlan247 localIndex247 17901571622407 34976332349439 localTags247 = true := by decide +kernel

theorem localCovered247 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901571622407 x) (upper : packedSubset x 34976332349439)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan247 localIndex247 localIndexSound247
    localCoverage247 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows247 kept (equal rfl ▸ correct) noClique

private def localKeys248 : List Nat := []

private def localRows248 : List LiftReceipt := []

private theorem alignedRows248 :
    localRows248.map (fun row => row.record.core) = localKeys248 := by rfl

private def localPlan248 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  
]
  ears := #[]
  accepted := localKeys248.contains
  exactCore := true

private def localIndex248 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound248 : checkSeedIndex localPlan248 localIndex248 = true :=
  index_of_summary_map localPlan248 (by decide +kernel)

private def localTags248 : Array Nat :=
  #[
  246
]

private theorem localCoverage248 :
    indexedCliqueCoverage localPlan248 localIndex248 17901571752455 34976332480511 localTags248 = true := by decide +kernel

theorem localCovered248 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901571752455 x) (upper : packedSubset x 34976332480511)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan248 localIndex248 localIndexSound248
    localCoverage248 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows248 kept (equal rfl ▸ correct) noClique

private def localKeys249 : List Nat := [17901571588631]

private def localRows249 : List LiftReceipt := [liftRows121[21]'(by decide)]

private theorem alignedRows249 :
    localRows249.map (fun row => row.record.core) = localKeys249 := by rfl

private def localPlan249 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[52]'(by decide), batch0[60]'(by decide), batch0[61]'(by decide), batch1[11]'(by decide), batch1[20]'(by decide), batch1[23]'(by decide),
  batch4[11]'(by decide), batch4[13]'(by decide), batch4[15]'(by decide), batch4[16]'(by decide), batch4[17]'(by decide), batch4[22]'(by decide),
  batch4[23]'(by decide), batch4[25]'(by decide), batch4[26]'(by decide), batch4[27]'(by decide), batch4[39]'(by decide), batch4[40]'(by decide),
  batch4[41]'(by decide), batch4[43]'(by decide), batch4[44]'(by decide), batch4[45]'(by decide), batch4[46]'(by decide), batch4[47]'(by decide),
  batch4[48]'(by decide), batch4[49]'(by decide), batch4[51]'(by decide), batch4[53]'(by decide), batch5[23]'(by decide), batch5[36]'(by decide),
  batch5[38]'(by decide), batch5[39]'(by decide), batch6[41]'(by decide), batch6[44]'(by decide), batch7[44]'(by decide), batch8[41]'(by decide),
  batch8[42]'(by decide), batch9[14]'(by decide), batch9[40]'(by decide), batch16[24]'(by decide), batch16[25]'(by decide), batch18[9]'(by decide),
  batch20[9]'(by decide), batch28[11]'(by decide), batch30[58]'(by decide), batch30[59]'(by decide), batch33[39]'(by decide), batch37[0]'(by decide),
  batch39[3]'(by decide), batch41[32]'(by decide), batch42[57]'(by decide), batch42[58]'(by decide), batch42[59]'(by decide), batch42[60]'(by decide),
  batch42[62]'(by decide), batch42[63]'(by decide), batch43[32]'(by decide), batch43[33]'(by decide), batch44[39]'(by decide), batch45[41]'(by decide),
  batch45[42]'(by decide), batch45[43]'(by decide), batch45[55]'(by decide), batch46[54]'(by decide), batch60[26]'(by decide)
]
  ears := #[]
  accepted := localKeys249.contains
  exactCore := true

private def localIndex249 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17905858134543, 3, [3, 8, 9], 24⟩, ⟨17918743036431, 3, [8, 9], 22⟩, ⟨17918743036439, 3, [0, 3, 7, 9], 21⟩, ⟨18451318981135, 3, [1, 4, 8], 24⟩, ⟨20100586422799, 3, [6, 8, 9], 21⟩, ⟨22299609678351, 3, [2, 3, 8], 24⟩,
  ⟨17901563168535, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩, ⟨17901563169423, 3, [6, 8, 9], 43⟩, ⟨17901563169551, 2, [1, 6, 8, 9], 31⟩, ⟨17901563170319, 3, [4, 6, 8, 9], 38⟩, ⟨17901563171415, 3, [0, 3, 8, 9], 36⟩,
  ⟨17901563171471, 3, [6, 8, 9], 37⟩, ⟨17901563172367, 3, [4, 6, 8, 9], 36⟩, ⟨17901563172375, 3, [3, 4, 6, 8], 35⟩, ⟨17901563173391, 3, [4, 6, 8, 9], 44⟩, ⟨17901563200031, 2, [1, 5, 8, 9], 30⟩, ⟨17901563200047, 2, [1, 3, 8, 9], 29⟩,
  ⟨17901563200055, 3, [0, 5, 8, 9], 27⟩, ⟨17901563200087, 3, [3, 5, 8, 9], 45⟩, ⟨17901563200143, 3, [1, 5, 8], 35⟩, ⟨17901563200151, 3, [0, 3, 5, 9], 33⟩, ⟨17901563200271, 3, [1, 5, 8, 9], 46⟩, ⟨17901563200279, 3, [0, 3, 5, 9], 53⟩,
  ⟨17901563201039, 3, [1, 3, 8, 9], 33⟩, ⟨17901563201047, 2, [3, 6, 7, 8], 30⟩, ⟨17901563204111, 3, [4, 6, 8, 9], 44⟩, ⟨17901563208207, 2, [1, 3, 4, 8], 28⟩, ⟨17901563462159, 3, [5, 8, 9], 40⟩, ⟨17901563695639, 3, [0, 3, 5, 9], 31⟩,
  ⟨17901563724303, 2, [1, 3, 5, 8, 9], 26⟩, ⟨17901563724311, 3, [0, 3, 5, 9], 33⟩, ⟨17901571557903, 3, [4, 6, 8, 9], 38⟩, ⟨17901571588623, 3, [5, 6, 8], 15⟩, ⟨17901579977239, 2, [0, 5, 6, 8], 25⟩, ⟨17901596754447, 3, [3, 8, 9], 30⟩,
  ⟨17901596754455, 3, [3, 5, 8, 9], 33⟩, ⟨17901626114583, 3, [9], 29⟩, ⟨17901630308879, 3, [3, 8, 9], 32⟩, ⟨17903710683663, 2, [3, 7, 8, 9], 22⟩, ⟨17903710683671, 2, [0, 5, 7, 9], 22⟩, ⟨17905858167319, 2, [0, 2, 3, 5, 9], 21⟩,
  ⟨17910153134615, 2, [0, 3, 7, 9], 20⟩, ⟨18451319013895, 3, [2, 5, 8], 24⟩, ⟨19001074827791, 2, [1, 2, 3, 5, 6], 17⟩, ⟨19001074827799, 2, [0, 2, 3, 5, 9], 17⟩, ⟨20100582261271, 3, [2, 3, 8], 19⟩, ⟨22299609711127, 3, [0, 5, 7, 8], 22⟩,
  ⟨26697652027927, 3, [0, 5, 8], 17⟩, ⟨17901559013943, 2, [0, 1, 4, 5, 9], 29⟩, ⟨17901563181591, 3, [0, 3, 4, 6], 39⟩, ⟨17901563201103, 3, [1, 4, 5, 8], 37⟩, ⟨17901563202103, 3, [0, 3, 8, 9], 34⟩, ⟨17901563204151, 3, [0, 3, 8, 9], 31⟩,
  ⟨17901563210263, 3, [0, 2, 4, 9], 35⟩, ⟨17901563212311, 2, [0, 4, 8, 9], 29⟩, ⟨17901563462199, 3, [0, 5, 8, 9], 34⟩, ⟨17901563466263, 3, [0, 5, 8, 9], 34⟩, ⟨17901567402519, 2, [0, 4, 5, 9], 29⟩, ⟨17901571588687, 3, [1, 6, 8, 9], 35⟩,
  ⟨17901571590679, 3, [0, 3, 8, 9], 29⟩, ⟨17901571592727, 3, [0, 3, 8, 9], 26⟩, ⟨17901571850775, 3, [0, 5, 8, 9], 29⟩, ⟨17901584171535, 3, [1, 4, 5, 8], 27⟩, ⟨17910161490447, 3, [6, 8, 9], 30⟩
]

private theorem localIndexSound249 : checkSeedIndex localPlan249 localIndex249 = true :=
  index_of_summary_map localPlan249 (by decide +kernel)

private def localTags249 : Array Nat :=
  #[
  1724076483106929646393377957452219438838469925161074698, 4022860717232131899340382847367440085295850725666455571, 395868799262951507335194074127774041866572245622984736811, 397018194302404105633467707932943888168982396663769468964,
  3256601254607680139049144342970379946981235082668605444, 392324938399846392213174972051775200698073268916775813159, 4405930526064281289436534928036316859776938712219652135, 394330326088218548110879450100627802428929619499041558551,
  394138764145610312003787156141260547029961291278250872852, 287354606081560066618430769738487580253606577642672150, 397592881591685855261861540636535699877033552477130981380, 394330326088218548089549494689918848683244595350030913589,
  393372516375177367553075202090960586215482221443196063756, 393474232505567318042068115632093682445477444661958348826, 397497104913184581258455893359217374080762135763567247431, 394330326088218548089549493659952735997808206633959952436,
  394138764145610311982254375604530905104013132487589040136, 392995339341059826421054477815569738816140479085792137223, 397784447827208441867436791066407549850969354929898389575, 4405930526062884770561152699871258961265104696338812978,
  383128361222739296789278384241450649947213725138685973, 1149387734443499493827227524350973741806933862767067182, 383128361423450427029073679053889340605863822067433478, 4405930526064282650586448781024888934178630757490491438,
  4405930526064293199329438736400186643534382493036974086, 766258001078234398110655958522811193294338998058487814, 287354697560610667435821847625692551401331691387879427, 287354606082955925817366632478176621155171907180298244,
  9679882042031254950949963376763939597378601408818708484, 4405930526064279247783548759074393610946660768246267916, 392893611518656777306106192200371969637744685616042938374, 392893611518656777306100999745057109781587479932357251080,
  373668646919
]

private theorem localCoverage249 :
    indexedCliqueCoverage localPlan249 localIndex249 17901571588615 34976332316671 localTags249 = true := by decide +kernel

theorem localCovered249 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901571588615 x) (upper : packedSubset x 34976332316671)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan249 localIndex249 localIndexSound249
    localCoverage249 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows249 kept (equal rfl ▸ correct) noClique

private def localKeys250 : List Nat := [17901571719703]

private def localRows250 : List LiftReceipt := [liftRows121[22]'(by decide)]

private theorem alignedRows250 :
    localRows250.map (fun row => row.record.core) = localKeys250 := by rfl

private def localPlan250 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[23]'(by decide), batch0[52]'(by decide), batch0[60]'(by decide), batch0[61]'(by decide), batch1[11]'(by decide), batch1[20]'(by decide),
  batch1[23]'(by decide), batch4[11]'(by decide), batch4[13]'(by decide), batch4[15]'(by decide), batch4[16]'(by decide), batch4[17]'(by decide),
  batch4[22]'(by decide), batch4[23]'(by decide), batch4[27]'(by decide), batch4[39]'(by decide), batch4[40]'(by decide), batch4[43]'(by decide),
  batch4[44]'(by decide), batch4[45]'(by decide), batch4[46]'(by decide), batch4[47]'(by decide), batch4[49]'(by decide), batch4[51]'(by decide),
  batch4[53]'(by decide), batch5[4]'(by decide), batch5[23]'(by decide), batch5[38]'(by decide), batch5[39]'(by decide), batch6[23]'(by decide),
  batch7[44]'(by decide), batch7[45]'(by decide), batch8[41]'(by decide), batch8[42]'(by decide), batch9[14]'(by decide), batch9[40]'(by decide),
  batch16[24]'(by decide), batch16[25]'(by decide), batch18[9]'(by decide), batch20[9]'(by decide), batch28[11]'(by decide), batch30[58]'(by decide),
  batch30[59]'(by decide), batch33[39]'(by decide), batch37[0]'(by decide), batch39[3]'(by decide), batch39[19]'(by decide), batch41[27]'(by decide),
  batch41[32]'(by decide), batch42[60]'(by decide), batch43[23]'(by decide), batch43[25]'(by decide), batch44[39]'(by decide), batch45[55]'(by decide),
  batch60[15]'(by decide), batch89[11]'(by decide), batch89[61]'(by decide), batch89[62]'(by decide)
]
  ears := #[]
  accepted := localKeys250.contains
  exactCore := true

private def localIndex250 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901563298319, 3, [5, 6, 9], 15⟩, ⟨17905858134543, 3, [3, 8, 9], 24⟩, ⟨17918743036431, 3, [8, 9], 22⟩, ⟨17918743036439, 3, [0, 3, 7, 9], 21⟩, ⟨18451318981135, 3, [1, 4, 8], 24⟩, ⟨20100586422799, 3, [6, 8, 9], 21⟩,
  ⟨22299609678351, 3, [2, 3, 8], 24⟩, ⟨17901563168535, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩, ⟨17901563169423, 3, [6, 8, 9], 43⟩, ⟨17901563169551, 2, [1, 6, 8, 9], 31⟩, ⟨17901563170319, 3, [4, 6, 8, 9], 38⟩,
  ⟨17901563171415, 3, [0, 3, 8, 9], 36⟩, ⟨17901563171471, 3, [6, 8, 9], 37⟩, ⟨17901563173391, 3, [4, 6, 8, 9], 44⟩, ⟨17901563200031, 2, [1, 5, 8, 9], 30⟩, ⟨17901563200047, 2, [1, 3, 8, 9], 29⟩, ⟨17901563200087, 3, [3, 5, 8, 9], 45⟩,
  ⟨17901563200143, 3, [1, 5, 8], 35⟩, ⟨17901563200151, 3, [0, 3, 5, 9], 33⟩, ⟨17901563200271, 3, [1, 5, 8, 9], 46⟩, ⟨17901563200279, 3, [0, 3, 5, 9], 53⟩, ⟨17901563201047, 2, [3, 6, 7, 8], 30⟩, ⟨17901563204111, 3, [4, 6, 8, 9], 44⟩,
  ⟨17901563208207, 2, [1, 3, 4, 8], 28⟩, ⟨17901563298383, 3, [1, 8, 9], 35⟩, ⟨17901563462159, 3, [5, 8, 9], 40⟩, ⟨17901563724303, 2, [1, 3, 5, 8, 9], 26⟩, ⟨17901563724311, 3, [0, 3, 5, 9], 33⟩, ⟨17901567494671, 3, [1, 4, 8, 9], 33⟩,
  ⟨17901579977239, 2, [0, 5, 6, 8], 25⟩, ⟨17901580075535, 2, [1, 6, 8, 9], 25⟩, ⟨17901596754447, 3, [3, 8, 9], 30⟩, ⟨17901596754455, 3, [3, 5, 8, 9], 33⟩, ⟨17901626114583, 3, [9], 29⟩, ⟨17901630308879, 3, [3, 8, 9], 32⟩,
  ⟨17903710683663, 2, [3, 7, 8, 9], 22⟩, ⟨17903710683671, 2, [0, 5, 7, 9], 22⟩, ⟨17905858167319, 2, [0, 2, 3, 5, 9], 21⟩, ⟨17910153134615, 2, [0, 3, 7, 9], 20⟩, ⟨18451319013895, 3, [2, 5, 8], 24⟩, ⟨19001074827791, 2, [1, 2, 3, 5, 6], 17⟩,
  ⟨19001074827799, 2, [0, 2, 3, 5, 9], 17⟩, ⟨20100582261271, 3, [2, 3, 8], 19⟩, ⟨22299609711127, 3, [0, 5, 7, 8], 22⟩, ⟨26697652027927, 3, [0, 5, 8], 17⟩, ⟨26697656222223, 3, [5, 6, 8], 17⟩, ⟨17901559007895, 2, [0, 2, 3, 5, 9], 31⟩,
  ⟨17901559013943, 2, [0, 1, 4, 5, 9], 29⟩, ⟨17901563204151, 3, [0, 3, 8, 9], 31⟩, ⟨17901563331127, 3, [0, 5, 8, 9], 31⟩, ⟨17901563335191, 3, [0, 3, 8, 9], 31⟩, ⟨17901567402519, 2, [0, 4, 5, 9], 29⟩, ⟨17901571850775, 3, [0, 5, 8, 9], 29⟩,
  ⟨17910153232911, 2, [0, 1, 3, 8, 9], 21⟩, ⟨17901563337239, 3, [0, 3, 8, 9], 34⟩, ⟨17901563299343, 3, [4, 5, 8, 9], 48⟩, ⟨17901571721751, 3, [0, 3, 8, 9], 34⟩
]

private theorem localIndexSound250 : checkSeedIndex localPlan250 localIndex250 = true :=
  index_of_summary_map localPlan250 (by decide +kernel)

private def localTags250 : Array Nat :=
  #[
  1724076483106929646393377957452219438838469925161074698, 4022860717232131899340382847367440085295850725666455571, 395581451964467337925105628876059283652888502859184668715, 2298771080231360411963249405702560499167579818549973025,
  392318921307174598218685346603629295220446041527987863577, 395294101742979893853195771673233287346838340293122986030, 287354697716720988061040023693394566823050293792083995, 287354606082957967579068017269910160575401821404528644,
  383128269901190792464753559344033892903247285509292036, 397203695306711590770546114990618789193075360343904026670, 383128269901190792485522746778173203416806454285369357, 383128269899792572198628773663894047956976010072883246,
  4405930526062884770618267093805354408271226661333893166, 395102576246812642175608096712973221207548502470910873612, 293342469901179662384578209546157324258201774397325315, 293341008354940841084598759578177558222567045094834180,
  574789685964616692375241761976180504818405877371240452, 393282685177975455243802829284510674112475885023254806535, 4405930526062884749282801918973821792604604161409089544, 393468297346481485606722923377939226383742567363264385036,
  397688611319466523042485670192320222884999436523996057608, 293355623415915640510842042709651955268878765211779075, 293365853882775466434208222220333735036434410608918532, 14271468582676505815938274548547426016140748053717843972,
  4405930526064279588050338789437252591435676711026819084, 392989392489960895359758781265655561303613724901052649479, 392989392489960895359753588572656213904663506436735045641, 639956619272
]

private theorem localCoverage250 :
    indexedCliqueCoverage localPlan250 localIndex250 17901571719687 34976332447743 localTags250 = true := by decide +kernel

theorem localCovered250 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901571719687 x) (upper : packedSubset x 34976332447743)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan250 localIndex250 localIndexSound250
    localCoverage250 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows250 kept (equal rfl ▸ correct) noClique

private def localKeys251 : List Nat := [17901571654167]

private def localRows251 : List LiftReceipt := [liftRows121[23]'(by decide)]

private theorem alignedRows251 :
    localRows251.map (fun row => row.record.core) = localKeys251 := by rfl

private def localPlan251 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[22]'(by decide), batch0[61]'(by decide), batch2[7]'(by decide), batch2[11]'(by decide), batch2[19]'(by decide), batch2[26]'(by decide),
  batch4[11]'(by decide), batch4[13]'(by decide), batch4[15]'(by decide), batch4[16]'(by decide), batch4[23]'(by decide), batch4[25]'(by decide),
  batch4[26]'(by decide), batch4[27]'(by decide), batch4[39]'(by decide), batch4[40]'(by decide), batch4[43]'(by decide), batch4[44]'(by decide),
  batch4[45]'(by decide), batch4[46]'(by decide), batch4[47]'(by decide), batch4[49]'(by decide), batch4[51]'(by decide), batch4[53]'(by decide),
  batch4[57]'(by decide), batch4[61]'(by decide), batch4[63]'(by decide), batch5[23]'(by decide), batch5[38]'(by decide), batch5[39]'(by decide),
  batch7[44]'(by decide), batch7[52]'(by decide), batch8[17]'(by decide), batch8[41]'(by decide), batch9[14]'(by decide), batch15[52]'(by decide),
  batch18[9]'(by decide), batch19[54]'(by decide), batch27[54]'(by decide), batch30[59]'(by decide), batch33[39]'(by decide), batch37[0]'(by decide),
  batch39[3]'(by decide), batch41[27]'(by decide), batch43[7]'(by decide), batch44[39]'(by decide), batch45[12]'(by decide), batch89[27]'(by decide),
  batch89[58]'(by decide), batch89[59]'(by decide)
]
  ears := #[]
  accepted := localKeys251.contains
  exactCore := true

private def localIndex251 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901563232783, 3, [1, 5, 9], 25⟩, ⟨17918743036439, 3, [0, 3, 7, 9], 21⟩, ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559039575, 3, [0, 4, 9], 33⟩, ⟨17901559040599, 3, [0, 2, 3, 9], 39⟩, ⟨17901559042647, 3, [0, 2, 3, 9], 39⟩,
  ⟨17901563168535, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩, ⟨17901563169423, 3, [6, 8, 9], 43⟩, ⟨17901563169551, 2, [1, 6, 8, 9], 31⟩, ⟨17901563171471, 3, [6, 8, 9], 37⟩, ⟨17901563172367, 3, [4, 6, 8, 9], 36⟩,
  ⟨17901563172375, 3, [3, 4, 6, 8], 35⟩, ⟨17901563173391, 3, [4, 6, 8, 9], 44⟩, ⟨17901563200031, 2, [1, 5, 8, 9], 30⟩, ⟨17901563200047, 2, [1, 3, 8, 9], 29⟩, ⟨17901563200087, 3, [3, 5, 8, 9], 45⟩, ⟨17901563200143, 3, [1, 5, 8], 35⟩,
  ⟨17901563200151, 3, [0, 3, 5, 9], 33⟩, ⟨17901563200271, 3, [1, 5, 8, 9], 46⟩, ⟨17901563200279, 3, [0, 3, 5, 9], 53⟩, ⟨17901563201047, 2, [3, 6, 7, 8], 30⟩, ⟨17901563204111, 3, [4, 6, 8, 9], 44⟩, ⟨17901563208207, 2, [1, 3, 4, 8], 28⟩,
  ⟨17901563232847, 3, [1, 8, 9], 43⟩, ⟨17901563233807, 3, [1, 8, 9], 35⟩, ⟨17901563234831, 2, [4, 5, 6, 9], 31⟩, ⟨17901563462159, 3, [5, 8, 9], 40⟩, ⟨17901563724303, 2, [1, 3, 5, 8, 9], 26⟩, ⟨17901563724311, 3, [0, 3, 5, 9], 33⟩,
  ⟨17901579977239, 2, [0, 5, 6, 8], 25⟩, ⟨17901584204303, 3, [4, 5, 9], 39⟩, ⟨17901592625687, 2, [0, 2, 3, 5, 9], 24⟩, ⟨17901596754447, 3, [3, 8, 9], 30⟩, ⟨17901626114583, 3, [9], 29⟩, ⟨17903706554903, 3, [0, 5, 7, 9], 31⟩,
  ⟨17905858167319, 2, [0, 2, 3, 5, 9], 21⟩, ⟨17910149005847, 3, [5, 7, 9], 23⟩, ⟨18451314885143, 3, [5, 7, 8], 32⟩, ⟨19001074827799, 2, [0, 2, 3, 5, 9], 17⟩, ⟨20100582261271, 3, [2, 3, 8], 19⟩, ⟨22299609711127, 3, [0, 5, 7, 8], 22⟩,
  ⟨26697652027927, 3, [0, 5, 8], 17⟩, ⟨17901559007895, 2, [0, 2, 3, 5, 9], 31⟩, ⟨17901563265591, 3, [0, 5, 8, 9], 39⟩, ⟨17901567402519, 2, [0, 4, 5, 9], 29⟩, ⟨17901567722007, 3, [0, 5, 8, 9], 31⟩, ⟨17901567466007, 3, [0, 3, 8, 9], 34⟩,
  ⟨17901571656215, 3, [0, 3, 8, 9], 34⟩, ⟨17901571658263, 3, [0, 3, 8, 9], 34⟩
]

private theorem localIndexSound251 : checkSeedIndex localPlan251 localIndex251 = true :=
  index_of_summary_map localPlan251 (by decide +kernel)

private def localTags251 : Array Nat :=
  #[
  1245159935487556992208201850657653875567015003570176017, 3927078284404074068174510350563953649944489787382759442, 395677231474247504972103364053586336498274855468351029290, 1819864762097626364566894663633449294530066347726999586,
  383128361378845895457011880581863003096424785638916120, 4405930526064281629723771127633894061169216960314212398, 4405930526064284011689954980486068649534390346307407890, 766258001078234398095078830262719167615734728438779906,
  287354697694419902580142479613395514312274192749559811, 287354606082955245325324946620737281204821059479404548, 383128269901190452104502185527548015099837932333039620, 396916412313429735538028879586286586766663978703533703214,
  393091118850862307143798956301084218293919603957055033370, 392995317418535266457510704755345487712985081672003485699, 6806445595243421470623757320442270092636498063536685059, 394234545116914430057195709393353389682426512261473828870,
  383128269899792551393094236496861209445080650261991433, 4405930526062884770550766442362776506456954204894527534, 394330326088218548089549168977970440019290450739197317124, 393953147592599369626625526503868356209646873973096648729,
  394623592469203636038613530268007858670313728347103035395, 6806460210527403722035306834989026096099403845448499203, 392893611518656777306121768377894111492251238762866475014, 393282663255450895280259055912273549500929810755578499083,
  4405930526062884749771195132462053938757782501828591623, 4537940419388186955781
]

private theorem localCoverage251 :
    indexedCliqueCoverage localPlan251 localIndex251 17901571654151 34976332513279 localTags251 = true := by decide +kernel

theorem localCovered251 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901571654151 x) (upper : packedSubset x 34976332513279)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan251 localIndex251 localIndexSound251
    localCoverage251 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows251 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8

namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys252 : List Nat := []

private def localRows252 : List LiftReceipt := []

private theorem alignedRows252 :
    localRows252.map (fun row => row.record.core) = localKeys252 := by rfl

private def localPlan252 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  
]
  ears := #[]
  accepted := localKeys252.contains
  exactCore := true

private def localIndex252 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound252 : checkSeedIndex localPlan252 localIndex252 = true :=
  index_of_summary_map localPlan252 (by decide +kernel)

private def localTags252 : Array Nat :=
  #[
  45
]

private theorem localCoverage252 :
    indexedCliqueCoverage localPlan252 localIndex252 17901561070087 34976330416127 localTags252 = true := by decide +kernel

theorem localCovered252 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901561070087 x) (upper : packedSubset x 34976330416127)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan252 localIndex252 localIndexSound252
    localCoverage252 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows252 kept (equal rfl ▸ correct) noClique

private def localKeys253 : List Nat := [17901565264407, 17901565264415, 17901582041623, 26697658286615]

private def localRows253 : List LiftReceipt := [liftRows121[24]'(by decide), liftRows121[27]'(by decide), liftRows121[26]'(by decide), liftRows121[25]'(by decide)]

private theorem alignedRows253 :
    localRows253.map (fun row => row.record.core) = localKeys253 := by rfl

private def localPlan253 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[52]'(by decide), batch0[60]'(by decide), batch0[61]'(by decide), batch1[11]'(by decide), batch1[20]'(by decide), batch1[23]'(by decide),
  batch1[24]'(by decide), batch4[11]'(by decide), batch4[13]'(by decide), batch4[15]'(by decide), batch4[16]'(by decide), batch4[17]'(by decide),
  batch4[22]'(by decide), batch4[23]'(by decide), batch4[24]'(by decide), batch4[27]'(by decide), batch4[28]'(by decide), batch5[13]'(by decide),
  batch5[16]'(by decide), batch5[26]'(by decide), batch5[34]'(by decide), batch5[44]'(by decide), batch5[45]'(by decide), batch5[46]'(by decide),
  batch5[47]'(by decide), batch5[48]'(by decide), batch5[49]'(by decide), batch5[50]'(by decide), batch5[51]'(by decide), batch5[52]'(by decide),
  batch5[53]'(by decide), batch5[56]'(by decide), batch5[57]'(by decide), batch7[40]'(by decide), batch8[32]'(by decide), batch8[46]'(by decide),
  batch9[30]'(by decide), batch9[46]'(by decide), batch16[11]'(by decide), batch16[16]'(by decide), batch16[31]'(by decide), batch18[13]'(by decide),
  batch20[12]'(by decide), batch20[30]'(by decide), batch20[40]'(by decide), batch28[6]'(by decide), batch28[16]'(by decide), batch30[51]'(by decide),
  batch30[63]'(by decide), batch34[0]'(by decide), batch37[3]'(by decide), batch39[13]'(by decide), batch42[45]'(by decide), batch42[49]'(by decide),
  batch43[54]'(by decide), batch43[55]'(by decide), batch43[56]'(by decide), batch43[57]'(by decide), batch43[62]'(by decide), batch46[36]'(by decide),
  batch47[17]'(by decide), batch47[59]'(by decide), batch48[15]'(by decide), batch60[17]'(by decide), batch86[5]'(by decide)
]
  ears := #[]
  accepted := localKeys253.contains
  exactCore := true

private def localIndex253 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17905858134543, 3, [3, 8, 9], 24⟩, ⟨17918743036431, 3, [8, 9], 22⟩, ⟨17918743036439, 3, [0, 3, 7, 9], 21⟩, ⟨18451318981135, 3, [1, 4, 8], 24⟩, ⟨20100586422799, 3, [6, 8, 9], 21⟩, ⟨22299609678351, 3, [2, 3, 8], 24⟩,
  ⟨22299672592919, 2, [0, 2, 6, 7, 8], 14⟩, ⟨17901563168535, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩, ⟨17901563169423, 3, [6, 8, 9], 43⟩, ⟨17901563169551, 2, [1, 6, 8, 9], 31⟩, ⟨17901563170319, 3, [4, 6, 8, 9], 38⟩,
  ⟨17901563171415, 3, [0, 3, 8, 9], 36⟩, ⟨17901563171471, 3, [6, 8, 9], 37⟩, ⟨17901563171599, 3, [6, 8, 9], 32⟩, ⟨17901563173391, 3, [4, 6, 8, 9], 44⟩, ⟨17901563175455, 3, [1, 3, 4, 8], 31⟩, ⟨17901563429407, 3, [4, 8, 9], 32⟩,
  ⟨17901563429527, 3, [3, 5, 7, 8], 35⟩, ⟨17901563691551, 2, [1, 5, 8, 9], 26⟩, ⟨17901563693591, 3, [0, 3, 4, 5], 31⟩, ⟨17901565264439, 3, [1, 6, 8, 9], 32⟩, ⟨17901565264527, 3, [5, 6, 8], 31⟩, ⟨17901565264535, 3, [6, 8, 9], 15⟩,
  ⟨17901565264655, 3, [1, 6, 8, 9], 33⟩, ⟨17901565264663, 2, [0, 3, 6, 8, 9], 30⟩, ⟨17901565266447, 3, [4, 6, 8, 9], 44⟩, ⟨17901565266455, 3, [0, 3, 4, 8], 25⟩, ⟨17901565268495, 3, [4, 6, 8, 9], 35⟩, ⟨17901565268503, 3, [4, 6, 8, 9], 35⟩,
  ⟨17901565272599, 3, [0, 3, 4, 8], 31⟩, ⟨17901565526551, 3, [4, 8, 9], 30⟩, ⟨17901565788695, 3, [5, 8, 9], 26⟩, ⟨17901579946519, 3, [3, 4, 6, 8], 31⟩, ⟨17901596721695, 3, [6, 8, 9], 32⟩, ⟨17901598818839, 3, [6, 8, 9], 24⟩,
  ⟨17901630276127, 3, [6, 8, 9], 30⟩, ⟨17901632373271, 3, [6, 8, 9], 15⟩, ⟨17903710650911, 3, [1, 4, 8], 26⟩, ⟨17903710651031, 3, [0, 3, 5, 9], 33⟩, ⟨17903712748055, 3, [1, 6, 8], 26⟩, ⟨17905856037399, 3, [3, 8, 9], 24⟩,
  ⟨17910151004695, 3, [2, 6, 9], 20⟩, ⟨17910169879063, 3, [0, 6, 9], 21⟩, ⟨17910220210711, 3, [0, 3, 4, 6], 30⟩, ⟨18451318981271, 3, [0, 6, 8], 19⟩, ⟨18451316883991, 3, [0, 4, 8], 24⟩, ⟨19001074795039, 2, [1, 2, 6, 8], 17⟩,
  ⟨19001076892183, 3, [6, 8, 9], 24⟩, ⟨20100584325655, 3, [6, 8, 9], 21⟩, ⟨22299607581207, 3, [2, 3, 8], 24⟩, ⟨26697656189471, 3, [1, 6, 8], 17⟩, ⟨17901563169495, 3, [0, 2, 3, 9], 33⟩, ⟨17901563170455, 3, [0, 4, 6], 35⟩,
  ⟨17901565264591, 3, [5, 6, 8], 33⟩, ⟨17901565264471, 3, [5, 6, 8], 31⟩, ⟨17901565266583, 3, [0, 6, 8, 9], 35⟩, ⟨17901565265431, 3, [4, 6, 8, 9], 44⟩, ⟨17901565788695, 3, [5, 6, 8, 9], 42⟩, ⟨17901577847447, 3, [6, 8, 9], 32⟩,
  ⟨17901598818839, 3, [0, 6, 8, 9], 33⟩, ⟨17901632373399, 3, [0, 6, 8, 9], 31⟩, ⟨17901644956183, 3, [6, 8, 9], 26⟩, ⟨17910155198999, 2, [0, 2, 4, 6, 9], 21⟩, ⟨26697670869527, 3, [0, 6, 8], 17⟩
]

private theorem localIndexSound253 : checkSeedIndex localPlan253 localIndex253 = true :=
  index_of_summary_map localPlan253 (by decide +kernel)

private def localTags253 : Array Nat :=
  #[
  1724076483106929646393377957452219438838469925161074698, 4022860717232131899340382847367440085295850725666455571, 2975254973459251273572855279801639291910918890897473579, 396730839696880062176848431578682580073205348667410677792,
  3735507572652208823695905100241804897189733972409323522, 396443429553825502850698455671241392511678339840022741032, 1245159935465256268371106770082483177068832900013101097, 3927078284404074068174510350563953649944489787382759442,
  395964521774680734595520565233936029512633272187130413098, 394623624622239657318478056302556590030225045192437796900, 2969248110027757063383897408405693854028420031537414152, 396635058725575959095552487254758590550912477521466425376,
  394432056924613310879657804854475474114982831899010863106, 397586879112558561913560659421336307282726231270014320643, 383128361691061071041026047106043074415762676010913846, 4405930526064280268651418709323923311584622671388278830,
  1149475513900827038840440408172907722023113131540942873, 394904979763341751413808773119170179924452240046674083846, 772248788057211732715663603038196994869287613415821345, 766258092490367089340736095189994312250961422893449219,
  287354697449113406808140229748819671933451192951373827, 395096573858651492518728342491545595700609815106001174532, 393186915898684435837378453230815481515062326365171945487, 393468297346481485627990571622499872953222674444697665638,
  574703366847893570289252188007343033122965542306058248, 393282664716952532611161974195240946393359826317916766215, 676466354850042934591797493588275875916352304575610888, 373668642861
]

private theorem localCoverage253 :
    indexedCliqueCoverage localPlan253 localIndex253 17901565264391 34976325992447 localTags253 = true := by decide +kernel

theorem localCovered253 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901565264391 x) (upper : packedSubset x 34976325992447)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan253 localIndex253 localIndexSound253
    localCoverage253 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows253 kept (equal rfl ▸ correct) noClique

private def localKeys254 : List Nat := []

private def localRows254 : List LiftReceipt := []

private theorem alignedRows254 :
    localRows254.map (fun row => row.record.core) = localKeys254 := by rfl

private def localPlan254 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[61]'(by decide), batch4[11]'(by decide), batch4[13]'(by decide), batch4[15]'(by decide), batch4[16]'(by decide), batch4[17]'(by decide),
  batch4[22]'(by decide), batch4[23]'(by decide), batch4[27]'(by decide), batch4[28]'(by decide), batch5[2]'(by decide), batch5[3]'(by decide),
  batch5[4]'(by decide), batch5[6]'(by decide), batch5[7]'(by decide), batch5[9]'(by decide), batch5[13]'(by decide), batch5[26]'(by decide),
  batch5[44]'(by decide), batch5[48]'(by decide), batch5[49]'(by decide), batch5[51]'(by decide), batch5[52]'(by decide), batch5[53]'(by decide),
  batch5[55]'(by decide), batch5[56]'(by decide), batch7[45]'(by decide), batch7[46]'(by decide), batch9[43]'(by decide), batch16[28]'(by decide),
  batch18[10]'(by decide), batch20[11]'(by decide), batch28[13]'(by decide), batch30[61]'(by decide), batch33[62]'(by decide), batch37[1]'(by decide),
  batch42[45]'(by decide), batch43[11]'(by decide), batch43[15]'(by decide), batch43[56]'(by decide), batch43[60]'(by decide), batch43[61]'(by decide),
  batch43[62]'(by decide), batch47[17]'(by decide)
]
  ears := #[]
  accepted := localKeys254.contains
  exactCore := true

private def localIndex254 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17918743036439, 3, [0, 3, 7, 9], 21⟩, ⟨17901563168535, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩, ⟨17901563169423, 3, [6, 8, 9], 43⟩, ⟨17901563169551, 2, [1, 6, 8, 9], 31⟩, ⟨17901563170319, 3, [4, 6, 8, 9], 38⟩,
  ⟨17901563171415, 3, [0, 3, 8, 9], 36⟩, ⟨17901563171471, 3, [6, 8, 9], 37⟩, ⟨17901563173391, 3, [4, 6, 8, 9], 44⟩, ⟨17901563175455, 3, [1, 3, 4, 8], 31⟩, ⟨17901563298335, 3, [0, 3, 4, 9], 26⟩, ⟨17901563298351, 3, [5, 8, 9], 32⟩,
  ⟨17901563298383, 3, [1, 8, 9], 35⟩, ⟨17901563298447, 3, [5, 8, 9], 33⟩, ⟨17901563298575, 3, [1, 5, 8, 9], 39⟩, ⟨17901563299351, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17901563429407, 3, [4, 8, 9], 32⟩, ⟨17901563691551, 2, [1, 5, 8, 9], 26⟩,
  ⟨17901565264439, 3, [1, 6, 8, 9], 32⟩, ⟨17901565264663, 2, [0, 3, 6, 8, 9], 30⟩, ⟨17901565266447, 3, [4, 6, 8, 9], 44⟩, ⟨17901565268495, 3, [4, 6, 8, 9], 35⟩, ⟨17901565268503, 3, [4, 6, 8, 9], 35⟩, ⟨17901565272599, 3, [0, 3, 4, 8], 31⟩,
  ⟨17901561201175, 3, [5, 6, 9], 15⟩, ⟨17901565526551, 3, [4, 8, 9], 30⟩, ⟨17901580075535, 2, [1, 6, 8, 9], 25⟩, ⟨17901580075543, 2, [0, 3, 4, 8, 9], 25⟩, ⟨17901630407191, 3, [0, 3, 8, 9], 24⟩, ⟨17903710781975, 3, [0, 5, 6, 9], 40⟩,
  ⟨17905858265623, 3, [0, 3, 5, 9], 39⟩, ⟨17910153232919, 3, [0, 6, 7, 9], 32⟩, ⟨18451319112215, 3, [0, 8, 9], 19⟩, ⟨19001074926103, 3, [0, 3, 5], 23⟩, ⟨20100586553879, 3, [4, 7, 8], 18⟩, ⟨22299609809431, 3, [0, 5, 7, 8], 17⟩,
  ⟨17901563169495, 3, [0, 2, 3, 9], 33⟩, ⟨17901563298519, 3, [3, 5, 8, 9], 33⟩, ⟨17901563300439, 3, [3, 5, 8, 9], 33⟩, ⟨17901565266583, 3, [0, 6, 8, 9], 35⟩, ⟨17901561201303, 3, [3, 8, 9], 33⟩, ⟨17901561203223, 2, [0, 3, 4, 8, 9], 31⟩,
  ⟨17901565788695, 3, [5, 6, 8, 9], 42⟩, ⟨17901598818839, 3, [0, 6, 8, 9], 33⟩
]

private theorem localIndexSound254 : checkSeedIndex localPlan254 localIndex254 = true :=
  index_of_summary_map localPlan254 (by decide +kernel)

private def localTags254 : Array Nat :=
  #[
  1724076483106929646393377957452219438838469925161074698, 4022860717232131899340382847367440085295850725666455571, 394910993934125324680322577135066230496531054047212539928, 393276703251171744501803029402821767492194876386316980266,
  287354697582915836305122442967253256648998607184269338, 766313538164127777812190394900874966053540623060697092, 4405930526062884749282794308193413022417126920795979779, 394426107059522666143196890745285607189827607280116633622,
  4405930526062884749480101672920288019228628313027317767, 394240524121049382398334835251243848831234647219761516550, 293333701337370580937681450267875281332023676710944771, 293332239813432504836232623441431344248375842674966532,
  574789685830818686549029520957771999298368070661046276, 392707996427147472260112612266550773098419510216541863943, 4405930526062884749282801918966567776518314543622062088, 392893611518656777284838542767381631799381826856133201926,
  393755640260393839767664788842789074075442993326482395138, 392612209609836804882853218244039203545603478467220017157, 29605079963075917120485805021126732283907
]

private theorem localCoverage254 :
    indexedCliqueCoverage localPlan254 localIndex254 17901565395463 34976326123519 localTags254 = true := by decide +kernel

theorem localCovered254 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901565395463 x) (upper : packedSubset x 34976326123519)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan254 localIndex254 localIndexSound254
    localCoverage254 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows254 kept (equal rfl ▸ correct) noClique

private def localKeys255 : List Nat := []

private def localRows255 : List LiftReceipt := []

private theorem alignedRows255 :
    localRows255.map (fun row => row.record.core) = localKeys255 := by rfl

private def localPlan255 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[22]'(by decide), batch0[61]'(by decide), batch2[3]'(by decide), batch2[7]'(by decide), batch2[11]'(by decide), batch2[15]'(by decide),
  batch2[18]'(by decide), batch2[19]'(by decide), batch2[20]'(by decide), batch2[21]'(by decide), batch2[26]'(by decide), batch4[11]'(by decide),
  batch4[13]'(by decide), batch4[15]'(by decide), batch4[16]'(by decide), batch4[17]'(by decide), batch4[23]'(by decide), batch4[25]'(by decide),
  batch4[26]'(by decide), batch4[27]'(by decide), batch4[55]'(by decide), batch4[56]'(by decide), batch4[57]'(by decide), batch4[58]'(by decide),
  batch4[59]'(by decide), batch4[60]'(by decide), batch4[61]'(by decide), batch4[62]'(by decide), batch4[63]'(by decide), batch5[0]'(by decide),
  batch5[1]'(by decide), batch5[24]'(by decide), batch5[40]'(by decide), batch5[44]'(by decide), batch5[48]'(by decide), batch5[52]'(by decide),
  batch5[53]'(by decide), batch5[54]'(by decide), batch5[56]'(by decide), batch8[43]'(by decide), batch16[26]'(by decide), batch18[13]'(by decide),
  batch20[10]'(by decide), batch28[12]'(by decide), batch30[63]'(by decide), batch34[0]'(by decide), batch37[3]'(by decide), batch41[11]'(by decide),
  batch43[56]'(by decide), batch43[57]'(by decide), batch43[58]'(by decide), batch43[59]'(by decide), batch43[62]'(by decide), batch46[28]'(by decide),
  batch46[37]'(by decide), batch47[60]'(by decide)
]
  ears := #[]
  accepted := localKeys255.contains
  exactCore := true

private def localIndex255 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901563232783, 3, [1, 5, 9], 25⟩, ⟨17918743036439, 3, [0, 3, 7, 9], 21⟩, ⟨17901559038671, 3, [1, 2, 5, 9], 33⟩, ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559039575, 3, [0, 4, 9], 33⟩, ⟨17901559039767, 3, [0, 3, 5], 32⟩,
  ⟨17901559040591, 3, [1, 4, 9], 33⟩, ⟨17901559040599, 3, [0, 2, 3, 9], 39⟩, ⟨17901559040655, 3, [4, 5, 9], 33⟩, ⟨17901559040783, 3, [4, 5, 9], 33⟩, ⟨17901559042647, 3, [0, 2, 3, 9], 39⟩, ⟨17901563168535, 2, [3, 4, 6, 8, 9], 30⟩,
  ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩, ⟨17901563169423, 3, [6, 8, 9], 43⟩, ⟨17901563169551, 2, [1, 6, 8, 9], 31⟩, ⟨17901563170319, 3, [4, 6, 8, 9], 38⟩, ⟨17901563171471, 3, [6, 8, 9], 37⟩, ⟨17901563172367, 3, [4, 6, 8, 9], 36⟩,
  ⟨17901563172375, 3, [3, 4, 6, 8], 35⟩, ⟨17901563173391, 3, [4, 6, 8, 9], 44⟩, ⟨17901563232799, 2, [1, 2, 5, 9], 30⟩, ⟨17901563232815, 2, [1, 5, 6, 9], 29⟩, ⟨17901563232847, 3, [1, 8, 9], 43⟩, ⟨17901563232855, 3, [0, 3, 5], 31⟩,
  ⟨17901563232911, 3, [5, 8, 9], 43⟩, ⟨17901563233039, 3, [5, 8, 9], 43⟩, ⟨17901563233807, 3, [1, 8, 9], 35⟩, ⟨17901563233815, 3, [0, 2, 4, 9], 31⟩, ⟨17901563234831, 2, [4, 5, 6, 9], 31⟩, ⟨17901563236879, 2, [4, 5, 6, 9], 31⟩,
  ⟨17901563240975, 2, [1, 4, 8, 9], 28⟩, ⟨17901563494927, 2, [1, 5, 8, 9], 27⟩, ⟨17901563757071, 3, [1, 8, 9], 43⟩, ⟨17901565264439, 3, [1, 6, 8, 9], 32⟩, ⟨17901565264663, 2, [0, 3, 6, 8, 9], 30⟩, ⟨17901565268503, 3, [4, 6, 8, 9], 35⟩,
  ⟨17901565272599, 3, [0, 3, 4, 8], 31⟩, ⟨17901565329943, 3, [5, 6, 8], 15⟩, ⟨17901565526551, 3, [4, 8, 9], 30⟩, ⟨17901596787223, 3, [0, 3, 5, 6], 28⟩, ⟨17903710716439, 3, [0, 5, 7, 9], 33⟩, ⟨17905856037399, 3, [3, 8, 9], 24⟩,
  ⟨17910153167383, 3, [0, 3, 6, 9], 21⟩, ⟨18451319046679, 2, [0, 2, 6, 7, 8], 18⟩, ⟨19001076892183, 3, [6, 8, 9], 24⟩, ⟨20100584325655, 3, [6, 8, 9], 21⟩, ⟨22299607581207, 3, [2, 3, 8], 24⟩, ⟨17901559041687, 3, [0, 2, 4, 9], 33⟩,
  ⟨17901565266583, 3, [0, 6, 8, 9], 35⟩, ⟨17901565265431, 3, [4, 6, 8, 9], 44⟩, ⟨17901561135767, 3, [0, 3, 8, 9], 46⟩, ⟨17901561137687, 3, [0, 3, 8, 9], 33⟩, ⟨17901565788695, 3, [5, 6, 8, 9], 42⟩, ⟨17901580009999, 2, [0, 3, 4, 8], 26⟩,
  ⟨17901577912855, 3, [0, 5, 6, 8], 30⟩, ⟨17901628244503, 3, [3, 8, 9], 32⟩
]

private theorem localIndexSound255 : checkSeedIndex localPlan255 localIndex255 = true :=
  index_of_summary_map localPlan255 (by decide +kernel)

private def localTags255 : Array Nat :=
  #[
  1724076483106929646393377957452219438838469925161074698, 4022860717232131899340382847367440085295850725666455571, 397497074313932086668714094020742488758796229902852821029, 397401236252027536311624994597642803401841116217294065716,
  287354697828229137724463111601098274291316483510177824, 287354606082960009351153995778713355252692839956348932, 383128269901191472956795245201473232852190801276305412, 395102544093776620895743896231906901449338694359856578606,
  293352700769452901881495605604558107306533430361325571, 293361469221758257335739249175085558278274078280122372, 1149475513967728593871298435720587951238308507404861444, 395575478715172082808337147811900582689578216812498583558,
  393570047091409094706482955524626744829760326170300649481, 393474220813554219394845094362694145313877670658004484103, 383128269899792550894314210860695867077113728456654856, 4405930526062884770587115055673720756315470724147118126,
  383128361334241661652463816195275387812025805596069923, 1149387734443501195218292941609151748165849057765556270, 392797830547352659252552257329997677296668088915827556358, 394623604161216734685837201688693239073037773356231299097,
  394432030526595399931319062522310062004409940218548322311, 383128269899792550894314210872785069933027799075061768, 4405930526062884770602690124001587411121297553032871982, 4405930526062884749283119623907846267915291589918855186,
  574703368098130820183344961300541138703197187500740612, 393665794448175554149363234083670833204897023062970990599, 676472200945795238997592800898585206737018448771219464, 9488320099244612882066925018194534831050952054661120008,
  87
]

private theorem localCoverage255 :
    indexedCliqueCoverage localPlan255 localIndex255 17901565329927 34976326057983 localTags255 = true := by decide +kernel

theorem localCovered255 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901565329927 x) (upper : packedSubset x 34976326057983)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan255 localIndex255 localIndexSound255
    localCoverage255 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows255 kept (equal rfl ▸ correct) noClique

private def localKeys256 : List Nat := []

private def localRows256 : List LiftReceipt := []

private theorem alignedRows256 :
    localRows256.map (fun row => row.record.core) = localKeys256 := by rfl

private def localPlan256 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[22]'(by decide), batch0[61]'(by decide), batch2[7]'(by decide), batch2[11]'(by decide), batch2[19]'(by decide), batch2[26]'(by decide),
  batch4[11]'(by decide), batch4[13]'(by decide), batch4[15]'(by decide), batch4[16]'(by decide), batch4[17]'(by decide), batch4[23]'(by decide),
  batch4[25]'(by decide), batch4[26]'(by decide), batch4[55]'(by decide), batch4[56]'(by decide), batch4[57]'(by decide), batch4[59]'(by decide),
  batch4[60]'(by decide), batch4[61]'(by decide), batch4[63]'(by decide), batch5[0]'(by decide), batch5[1]'(by decide), batch5[9]'(by decide),
  batch5[24]'(by decide), batch5[40]'(by decide), batch5[44]'(by decide), batch5[48]'(by decide), batch5[52]'(by decide), batch5[53]'(by decide),
  batch5[54]'(by decide), batch5[56]'(by decide), batch7[18]'(by decide), batch7[46]'(by decide), batch8[23]'(by decide), batch8[44]'(by decide),
  batch9[23]'(by decide), batch15[59]'(by decide), batch18[10]'(by decide), batch19[61]'(by decide), batch27[61]'(by decide), batch30[43]'(by decide),
  batch33[47]'(by decide), batch37[1]'(by decide), batch39[20]'(by decide), batch41[56]'(by decide), batch43[49]'(by decide), batch43[56]'(by decide),
  batch43[58]'(by decide), batch43[59]'(by decide), batch89[22]'(by decide)
]
  ears := #[]
  accepted := localKeys256.contains
  exactCore := true

private def localIndex256 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901563232783, 3, [1, 5, 9], 25⟩, ⟨17918743036439, 3, [0, 3, 7, 9], 21⟩, ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559039575, 3, [0, 4, 9], 33⟩, ⟨17901559040599, 3, [0, 2, 3, 9], 39⟩, ⟨17901559042647, 3, [0, 2, 3, 9], 39⟩,
  ⟨17901563168535, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩, ⟨17901563169423, 3, [6, 8, 9], 43⟩, ⟨17901563169551, 2, [1, 6, 8, 9], 31⟩, ⟨17901563170319, 3, [4, 6, 8, 9], 38⟩, ⟨17901563171471, 3, [6, 8, 9], 37⟩,
  ⟨17901563172367, 3, [4, 6, 8, 9], 36⟩, ⟨17901563172375, 3, [3, 4, 6, 8], 35⟩, ⟨17901563232799, 2, [1, 2, 5, 9], 30⟩, ⟨17901563232815, 2, [1, 5, 6, 9], 29⟩, ⟨17901563232847, 3, [1, 8, 9], 43⟩, ⟨17901563232911, 3, [5, 8, 9], 43⟩,
  ⟨17901563233039, 3, [5, 8, 9], 43⟩, ⟨17901563233807, 3, [1, 8, 9], 35⟩, ⟨17901563234831, 2, [4, 5, 6, 9], 31⟩, ⟨17901563236879, 2, [4, 5, 6, 9], 31⟩, ⟨17901563240975, 2, [1, 4, 8, 9], 28⟩, ⟨17901563299351, 2, [3, 4, 6, 8, 9], 30⟩,
  ⟨17901563494927, 2, [1, 5, 8, 9], 27⟩, ⟨17901563757071, 3, [1, 8, 9], 43⟩, ⟨17901565264439, 3, [1, 6, 8, 9], 32⟩, ⟨17901565264663, 2, [0, 3, 6, 8, 9], 30⟩, ⟨17901565268503, 3, [4, 6, 8, 9], 35⟩, ⟨17901565272599, 3, [0, 3, 4, 8], 31⟩,
  ⟨17901565329943, 3, [5, 6, 8], 15⟩, ⟨17901565526551, 3, [4, 8, 9], 30⟩, ⟨17901575946767, 3, [4, 5, 8], 32⟩, ⟨17901580075543, 2, [0, 3, 4, 8, 9], 25⟩, ⟨17901592723991, 3, [0, 3, 5, 9], 37⟩, ⟨17901596852751, 3, [5, 8, 9], 28⟩,
  ⟨17901626278423, 3, [4, 5, 6, 9], 35⟩, ⟨17903706653207, 3, [0, 5, 7, 9], 25⟩, ⟨17905858265623, 3, [0, 3, 5, 9], 39⟩, ⟨17910149104151, 3, [0, 3, 7, 9], 37⟩, ⟨18451314983447, 3, [0, 5, 8, 9], 21⟩, ⟨19001070797335, 3, [0, 3, 5, 7], 25⟩,
  ⟨20100582425111, 3, [4, 7, 8], 18⟩, ⟨22299609809431, 3, [0, 5, 7, 8], 17⟩, ⟨26697656320535, 3, [0, 3, 8], 17⟩, ⟨17901559169751, 3, [0, 3, 5, 9], 41⟩, ⟨17901563888151, 3, [0, 3, 5, 7], 33⟩, ⟨17901565266583, 3, [0, 6, 8, 9], 35⟩,
  ⟨17901561135767, 3, [0, 3, 8, 9], 46⟩, ⟨17901561137687, 3, [0, 3, 8, 9], 33⟩, ⟨17901565264471, 3, [3, 6, 8, 9], 40⟩
]

private theorem localIndexSound256 : checkSeedIndex localPlan256 localIndex256 = true :=
  index_of_summary_map localPlan256 (by decide +kernel)

private def localTags256 : Array Nat :=
  #[
  1724076483106929646393377957452219438838469925161074698, 4022860717232131899340382847367440085295850725666455571, 395773013907075574032390037660734793701317144074910564395, 2298771080231360411963249405673545855215522650859311138,
  4405930526064280608861416096296671910928070278777929753, 394905011916043256432748255484393951775038170206559146011, 392510487633440305091558146116069383876534035018636791825, 287354606081560066618430452857269594506236562009231376,
  383128269901190111951942686052455242438211532602867716, 383128269899792572188244655315799478285940570088800302, 4405930526062884770597497114089589955113728710512279598, 394240535813062481045558180880722510561498804467222122501,
  293341009023963197040517453824324701164281016782946307, 293339546563393822600782455053380504394837240377638916, 14367249553735311248731064410987402415244231463129710596, 383128361490352322560048913201440829714282831843950603,
  4405930526064281629749732611926568199311869437664428078, 4405930526064281289363519753817408183366634439881854982, 766258001078234398089887088001321939837567386917015554, 287354697538309922237291224484156814681657781195636739,
  287354606082955585534999711539713157780282996140408836, 9679880580395813148855861434229892571459410083103768580, 4405930526064279247773164165357323955689599775587827724, 392893611518656777306106192358828294666273360803130839046,
  392510487633440305091511411799847094771717731248652095496, 644251586567
]

private theorem localCoverage256 :
    indexedCliqueCoverage localPlan256 localIndex256 17901565460999 34976326189055 localTags256 = true := by decide +kernel

theorem localCovered256 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901565460999 x) (upper : packedSubset x 34976326189055)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan256 localIndex256 localIndexSound256
    localCoverage256 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows256 kept (equal rfl ▸ correct) noClique

private def localKeys257 : List Nat := []

private def localRows257 : List LiftReceipt := []

private theorem alignedRows257 :
    localRows257.map (fun row => row.record.core) = localKeys257 := by rfl

private def localPlan257 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  
]
  ears := #[]
  accepted := localKeys257.contains
  exactCore := true

private def localIndex257 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound257 : checkSeedIndex localPlan257 localIndex257 = true :=
  index_of_summary_map localPlan257 (by decide +kernel)

private def localTags257 : Array Nat :=
  #[
  1043680002064
]

private theorem localCoverage257 :
    indexedCliqueCoverage localPlan257 localIndex257 17901565297159 34976326221823 localTags257 = true := by decide +kernel

theorem localCovered257 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901565297159 x) (upper : packedSubset x 34976326221823)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan257 localIndex257 localIndexSound257
    localCoverage257 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows257 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8

namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys258 : List Nat := []

private def localRows258 : List LiftReceipt := []

private theorem alignedRows258 :
    localRows258.map (fun row => row.record.core) = localKeys258 := by rfl

private def localPlan258 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  
]
  ears := #[]
  accepted := localKeys258.contains
  exactCore := true

private def localIndex258 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound258 : checkSeedIndex localPlan258 localIndex258 = true :=
  index_of_summary_map localPlan258 (by decide +kernel)

private def localTags258 : Array Nat :=
  #[
  183
]

private theorem localCoverage258 :
    indexedCliqueCoverage localPlan258 localIndex258 17901573652999 34976334610431 localTags258 = true := by decide +kernel

theorem localCovered258 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17901573652999 x) (upper : packedSubset x 34976334610431)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan258 localIndex258 localIndexSound258
    localCoverage258 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows258 kept (equal rfl ▸ correct) noClique

private def localKeys259 : List Nat := []

private def localRows259 : List LiftReceipt := []

private theorem alignedRows259 :
    localRows259.map (fun row => row.record.core) = localKeys259 := by rfl

private def localPlan259 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  
]
  ears := #[]
  accepted := localKeys259.contains
  exactCore := true

private def localIndex259 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound259 : checkSeedIndex localPlan259 localIndex259 = true :=
  index_of_summary_map localPlan259 (by decide +kernel)

private def localTags259 : Array Nat :=
  #[
  46
]

private theorem localCoverage259 :
    indexedCliqueCoverage localPlan259 localIndex259 17902632714759 34977393435175 localTags259 = true := by decide +kernel

theorem localCovered259 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902632714759 x) (upper : packedSubset x 34977393435175)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan259 localIndex259 localIndexSound259
    localCoverage259 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows259 kept (equal rfl ▸ correct) noClique

private def localKeys260 : List Nat := [17902632714775, 17902649491991, 17902666269207, 17902699823639, 17902716600855, 17902733378071, 17904780198423, 17904796975639, 17904813752855, 17904847307287, 17906927682071, 17906961236503, 17906994790935, 17909075165719, 17911222649367, 17911256203799, 17911289758231, 17913370133015, 17913403687447, 17915517616663, 17915551171095, 17919812583959, 17919879692823, 17921960067607, 17924107551255, 17928402518551, 17930550002199, 18452388528663, 18454536012311, 19002144342551, 20101655970327, 26698725736983, 26698742514199, 26698792845847]

private def localRows260 : List LiftReceipt := [liftRows121[28]'(by decide), liftRows122[26]'(by decide), liftRows122[19]'(by decide), liftRows122[13]'(by decide), liftRows122[29]'(by decide), liftRows122[25]'(by decide), liftRows122[7]'(by decide), liftRows122[28]'(by decide), liftRows122[23]'(by decide), liftRows122[18]'(by decide), liftRows122[4]'(by decide), liftRows122[21]'(by decide), liftRows122[17]'(by decide), liftRows122[12]'(by decide), liftRows122[2]'(by decide), liftRows122[20]'(by decide), liftRows122[16]'(by decide), liftRows122[10]'(by decide), liftRows122[24]'(by decide), liftRows122[6]'(by decide), liftRows122[22]'(by decide), liftRows122[1]'(by decide), liftRows122[15]'(by decide), liftRows122[9]'(by decide), liftRows122[5]'(by decide), liftRows122[3]'(by decide), liftRows122[11]'(by decide), liftRows122[0]'(by decide), liftRows122[8]'(by decide), liftRows121[31]'(by decide), liftRows121[30]'(by decide), liftRows121[29]'(by decide), liftRows122[27]'(by decide), liftRows122[14]'(by decide)]

private theorem alignedRows260 :
    localRows260.map (fun row => row.record.core) = localKeys260 := by rfl

private def localPlan260 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch1[0]'(by decide), batch1[24]'(by decide), batch1[26]'(by decide), batch1[31]'(by decide), batch1[32]'(by decide), batch1[33]'(by decide),
  batch14[57]'(by decide), batch17[9]'(by decide), batch18[56]'(by decide), batch19[13]'(by decide), batch19[25]'(by decide), batch20[42]'(by decide),
  batch20[63]'(by decide), batch21[6]'(by decide), batch22[4]'(by decide), batch22[13]'(by decide), batch28[56]'(by decide), batch28[57]'(by decide),
  batch29[17]'(by decide), batch29[18]'(by decide), batch29[19]'(by decide), batch29[44]'(by decide), batch29[58]'(by decide), batch30[5]'(by decide),
  batch31[37]'(by decide), batch32[13]'(by decide), batch32[14]'(by decide), batch32[15]'(by decide), batch32[25]'(by decide), batch32[37]'(by decide),
  batch32[44]'(by decide), batch32[52]'(by decide), batch33[21]'(by decide), batch34[24]'(by decide), batch34[34]'(by decide), batch34[60]'(by decide),
  batch34[61]'(by decide), batch35[14]'(by decide), batch35[28]'(by decide), batch35[43]'(by decide), batch35[53]'(by decide), batch36[20]'(by decide),
  batch36[31]'(by decide), batch37[41]'(by decide), batch37[55]'(by decide), batch37[57]'(by decide), batch38[2]'(by decide), batch39[61]'(by decide),
  batch40[5]'(by decide), batch40[7]'(by decide), batch40[38]'(by decide), batch40[45]'(by decide), batch40[56]'(by decide), batch55[16]'(by decide),
  batch58[13]'(by decide), batch58[18]'(by decide), batch59[30]'(by decide), batch59[49]'(by decide), batch61[35]'(by decide), batch61[62]'(by decide),
  batch62[0]'(by decide), batch62[2]'(by decide), batch63[63]'(by decide), batch64[8]'(by decide), batch64[12]'(by decide), batch64[35]'(by decide),
  batch64[36]'(by decide), batch82[27]'(by decide), batch82[35]'(by decide), batch82[39]'(by decide), batch83[9]'(by decide), batch86[54]'(by decide)
]
  ears := #[]
  accepted := localKeys260.contains
  exactCore := true

private def localIndex260 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨22299672592919, 2, [0, 2, 6, 7, 8], 14⟩, ⟨22300679225879, 3, [5, 7, 8, 9], 15⟩, ⟨26699799478807, 3, [0, 4, 8], 17⟩, ⟨26701946962455, 3, [0, 5, 8], 15⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩,
  ⟨17902683046423, 3, [5, 6, 8, 9], 21⟩, ⟨17903807119895, 3, [0, 6, 9], 26⟩, ⟨17905937826327, 3, [0, 6, 9], 26⟩, ⟨17906944459287, 3, [0, 5, 6], 23⟩, ⟨17908068532759, 3, [0, 6, 9], 26⟩, ⟨17910232793623, 3, [0, 4, 6], 24⟩,
  ⟨17911239426583, 3, [4, 7, 8, 9], 20⟩, ⟨17912313168407, 2, [0, 1, 4, 6, 7], 20⟩, ⟨17918822728215, 2, [4, 6, 7, 8, 9], 19⟩, ⟨17919829361175, 2, [0, 1, 5, 6, 7], 19⟩, ⟨18451398672919, 3, [0, 6, 8], 24⟩, ⟨18451415450135, 3, [0, 6, 8], 24⟩,
  ⟨18452405305879, 3, [0, 4, 8], 16⟩, ⟨18452422083095, 2, [0, 1, 7, 8, 9], 18⟩, ⟨18452455637527, 2, [1, 6, 7, 8, 9], 18⟩, ⟨18456683495959, 3, [0, 4, 5], 17⟩, ⟨18460978463255, 2, [0, 1, 7, 8, 9], 18⟩, ⟨18469568397847, 2, [0, 1, 7, 8, 9], 18⟩,
  ⟨19001154486807, 3, [0, 6, 8], 24⟩, ⟨19002161119767, 3, [4, 5, 9], 19⟩, ⟨19002177896983, 3, [3, 5, 8, 9], 27⟩, ⟨19002211451415, 2, [3, 6, 7, 8, 9], 17⟩, ⟨19004291826199, 3, [0, 3, 7, 9], 33⟩, ⟨19006439309847, 3, [0, 3, 5, 9], 25⟩,
  ⟨19010734277143, 3, [3, 7, 8, 9], 27⟩, ⟨19019324211735, 3, [3, 7, 8, 9], 21⟩, ⟨19277022249495, 3, [0, 7, 9], 17⟩, ⟨20100615782935, 3, [0, 2, 8, 9], 18⟩, ⟨20100666114583, 3, [6, 7, 8], 19⟩, ⟨20101672747543, 3, [7, 8, 9], 23⟩,
  ⟨20101723079191, 2, [4, 6, 7, 8, 9], 16⟩, ⟨20103803453975, 2, [0, 1, 4, 6, 7], 16⟩, ⟨20105950937623, 3, [7, 8, 9], 17⟩, ⟨20110245904919, 3, [4, 6, 7, 9], 31⟩, ⟨20118835839511, 2, [0, 2, 6, 7, 9], 16⟩, ⟨20651411784215, 2, [0, 1, 7, 8, 9], 16⟩,
  ⟨20926289691159, 3, [0, 6, 9], 17⟩, ⟨22301769744919, 3, [4, 7, 8], 16⟩, ⟨22303934005783, 3, [0, 2, 5, 9], 29⟩, ⟨22306047934999, 3, [5, 7, 9], 23⟩, ⟨22318932836887, 3, [0, 1, 5, 7], 21⟩, ⟨26698759291415, 3, [5, 6, 8, 9], 17⟩,
  ⟨26714898973207, 2, [0, 6, 7, 8], 14⟩, ⟨26715905606167, 2, [5, 6, 7, 8, 9], 14⟩, ⟨26973603643927, 3, [0, 4, 9], 17⟩, ⟨27523359457815, 3, [0, 5, 9], 15⟩, ⟨28622871085591, 2, [0, 2, 6, 8, 9], 14⟩, ⟨17902750155287, 2, [4, 5, 6, 8, 9], 24⟩,
  ⟨17904830530071, 3, [0, 6, 9], 26⟩, ⟨17904864084503, 3, [0, 4, 6, 9], 31⟩, ⟨17907028345367, 3, [5, 6, 8, 9], 30⟩, ⟨17909108720151, 3, [0, 1, 3, 5], 25⟩, ⟨17911323312663, 3, [6, 7, 8, 9], 21⟩, ⟨17913437241879, 3, [6, 7, 8, 9], 21⟩,
  ⟨17915584725527, 3, [6, 7, 8, 9], 26⟩, ⟨17917665100311, 3, [0, 1, 3, 7], 19⟩, ⟨17922027176471, 3, [6, 7, 9], 24⟩, ⟨17924174660119, 3, [6, 7, 9], 24⟩, ⟨17926255034903, 3, [0, 1, 3, 7], 19⟩, ⟨17932697485847, 3, [5, 6, 7, 9], 17⟩,
  ⟨17933771227671, 3, [4, 5, 7, 9], 21⟩, ⟨22300712780311, 2, [3, 5, 7, 8, 9], 16⟩, ⟨22302826709527, 3, [5, 7, 8, 9], 19⟩, ⟨22304974193175, 3, [5, 7, 9], 17⟩, ⟨22309269160471, 3, [5, 7, 8, 9], 27⟩, ⟨26698809623063, 3, [0, 6, 8, 9], 22⟩
]

private theorem localIndexSound260 : checkSeedIndex localPlan260 localIndex260 = true :=
  index_of_summary_map localPlan260 (by decide +kernel)

private def localTags260 : Array Nat :=
  #[
  4118643150060188369397556847851211903877053527262560280, 4501768496800599021446818245873995289794061530234290223, 395389895867062828036341930853028509921581455748016246835, 3262573041620762676615396044189324767684913211946565671,
  3741476436617414528468560256369813862004639622488391719, 3256601345729918497873287622762576705378371777312915496, 394330317411111500794970926551248888338765023109305597991, 394527849588108950896236795621520075452090635911732596765,
  394432068616804832842589398932323181128114464716596117538, 3831295851486814617344306855399001115740197711753248807, 4118643150060188390608414276118487215590046013349036073, 392606270067115802788725299406132125676929182942781177903,
  392606270067115802788725299406132050229741980649244659758, 396730773837916547235269600162133185235924110369188286532, 392606270067115802788725299406132050228591873868634525733, 3262573042355293131444630295479477421022910149615226925,
  4022860717232131899340382847367440086460048808913731623, 4118643150060188369397880262155177365922123252878999595, 4118643150060188369397556852787331492147936357935743023, 3927078284404074068174549652671098275648201574909804591,
  3160818913771602660086587753142902823396763989267120170, 394240503751148697443885564979602605273948950434878521378, 4022860717232131899340382847367440085295868253698723902, 3927078284404074089271135980324295262135138468081106987,
  3735507572653591752440736687928646667224046143806308394, 3262539426815490359673733799974798692507283980351504424, 392324872632830241160977926166977127191542162132564443175, 395485714837430422621220953267747343445627806157472071712,
  398742174235303026361864930635267966038274161541907681306, 3927078284404074068174510350564029780803184187871465505, 392995393508233261396812357730799929088712276166331531306, 4501768496800599000376152045404177440928872420400037913,
  393186891143810531407994567080122792113020422116169875503, 395677241703999362786845709757705146902787676805363990560, 2975209666284063962519048608531002786325295631975321625, 395581399351142927508775830887369707337464768643467378720,
  397497030467788833686744807157525223836468426542064603160, 4149
]

private theorem localCoverage260 :
    indexedCliqueCoverage localPlan260 localIndex260 17902632714775 34977392640535 localTags260 = true := by decide +kernel

theorem localCovered260 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902632714775 x) (upper : packedSubset x 34977392640535)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan260 localIndex260 localIndexSound260
    localCoverage260 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows260 kept (equal rfl ▸ correct) noClique

private def localKeys261 : List Nat := [17902633239063, 17902650016279, 17902666793495, 17904780722711, 17906928206359, 17919813108247, 17921960591895, 17924108075543]

private def localRows261 : List LiftReceipt := [liftRows122[30]'(by decide), liftRows123[5]'(by decide), liftRows123[4]'(by decide), liftRows123[2]'(by decide), liftRows123[0]'(by decide), liftRows122[31]'(by decide), liftRows123[3]'(by decide), liftRows123[1]'(by decide)]

private theorem alignedRows261 :
    localRows261.map (fun row => row.record.core) = localKeys261 := by rfl

private def localPlan261 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[54]'(by decide), batch1[0]'(by decide), batch1[26]'(by decide), batch1[31]'(by decide), batch1[32]'(by decide), batch14[61]'(by decide),
  batch16[57]'(by decide), batch18[32]'(by decide), batch21[59]'(by decide), batch28[34]'(by decide), batch28[43]'(by decide), batch29[14]'(by decide),
  batch31[18]'(by decide), batch32[9]'(by decide), batch33[56]'(by decide), batch34[24]'(by decide), batch35[14]'(by decide), batch35[53]'(by decide),
  batch37[15]'(by decide), batch37[20]'(by decide), batch37[40]'(by decide), batch39[60]'(by decide), batch54[50]'(by decide), batch58[6]'(by decide),
  batch59[29]'(by decide), batch59[48]'(by decide), batch64[11]'(by decide), batch82[25]'(by decide)
]
  ears := #[]
  accepted := localKeys261.contains
  exactCore := true

private def localIndex261 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17910149431831, 3, [5, 6, 7, 9], 25⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨22300679225879, 3, [5, 7, 8, 9], 15⟩, ⟨26699799478807, 3, [0, 4, 8], 17⟩, ⟨26701946962455, 3, [0, 5, 8], 15⟩, ⟨17902700347927, 2, [5, 6, 7, 8, 9], 23⟩,
  ⟨17903740535319, 3, [0, 1, 5, 7], 23⟩, ⟨17905871241751, 3, [0, 5, 9], 26⟩, ⟨17918756143639, 2, [4, 5, 7, 8, 9], 19⟩, ⟨18451332088343, 3, [0, 5, 8], 27⟩, ⟨18451348865559, 3, [0, 5, 8], 26⟩, ⟨18452389052951, 2, [0, 1, 7, 8, 9], 18⟩,
  ⟨19001087902231, 2, [0, 2, 5, 6, 8], 17⟩, ⟨19002144866839, 3, [3, 5, 7, 9], 21⟩, ⟨20100582752791, 3, [0, 5, 7], 17⟩, ⟨20100615782935, 3, [0, 2, 8, 9], 18⟩, ⟨20103803453975, 2, [0, 1, 4, 6, 7], 16⟩, ⟨20118835839511, 2, [0, 2, 6, 7, 9], 16⟩,
  ⟨22299622785559, 3, [5, 7, 8], 16⟩, ⟨22299639562775, 3, [0, 2, 5, 7], 25⟩, ⟨22301753491991, 3, [0, 1, 5, 7], 33⟩, ⟨26698726261271, 2, [5, 6, 7, 8, 9], 14⟩, ⟨17902683570711, 2, [5, 6, 7, 8, 9], 25⟩, ⟨17904797499927, 2, [0, 1, 5, 6, 7], 23⟩,
  ⟨17906961760791, 3, [5, 7, 8, 9], 17⟩, ⟨17909075690007, 3, [0, 1, 3, 7], 17⟩, ⟨17925181817367, 3, [0, 1, 3, 7], 25⟩, ⟨22300679750167, 3, [5, 7, 8, 9], 19⟩
]

private theorem localIndexSound261 : checkSeedIndex localPlan261 localIndex261 = true :=
  index_of_summary_map localPlan261 (by decide +kernel)

private def localTags261 : Array Nat :=
  #[
  4118643150060188369397556847851211903877053527262560280, 4501768496800599000376152050328207494295973912036835375, 4022860717232131899340382852280589806287828006924390421, 4118643150060188369397879549084789370247446237824352299,
  3831295851486814617344305112357664657542868145634869295, 3927078284405460059419104425698867665300133818210582569, 3735507572653591752399197283073702754828430346828841002, 3065036388863749869123671854858696450411619908378492968,
  393570017952119479882848982144987701199164061349230805025, 393282673576616286431025698125122109612833555895183020042, 3831295851486814617343983044943342566657073907775836161, 392995311663026536668837747020769924404775261155334160425,
  17686944092183
]

private theorem localCoverage261 :
    indexedCliqueCoverage localPlan261 localIndex261 17902633239063 34977393164823 localTags261 = true := by decide +kernel

theorem localCovered261 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902633239063 x) (upper : packedSubset x 34977393164823)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan261 localIndex261 localIndexSound261
    localCoverage261 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows261 kept (equal rfl ▸ correct) noClique

private def localKeys262 : List Nat := [17902632976919, 17902633501207, 17902666531351, 17902667055639, 17904780460567, 17904814014999, 17906927944215, 17911222911511, 17911256465943, 17913370395159, 17913403949591, 17919812846103, 17919813370391, 17924107813399, 26698725999127]

private def localRows262 : List LiftReceipt := [liftRows123[6]'(by decide), liftRows123[18]'(by decide), liftRows123[14]'(by decide), liftRows123[20]'(by decide), liftRows123[12]'(by decide), liftRows123[16]'(by decide), liftRows123[10]'(by decide), liftRows123[9]'(by decide), liftRows123[15]'(by decide), liftRows123[13]'(by decide), liftRows123[17]'(by decide), liftRows123[8]'(by decide), liftRows123[19]'(by decide), liftRows123[11]'(by decide), liftRows123[7]'(by decide)]

private theorem alignedRows262 :
    localRows262.map (fun row => row.record.core) = localKeys262 := by rfl

private def localPlan262 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[34]'(by decide), batch0[54]'(by decide), batch1[0]'(by decide), batch1[26]'(by decide), batch1[31]'(by decide), batch1[32]'(by decide),
  batch1[33]'(by decide), batch14[50]'(by decide), batch18[4]'(by decide), batch18[31]'(by decide), batch18[43]'(by decide), batch19[22]'(by decide),
  batch20[29]'(by decide), batch21[17]'(by decide), batch22[18]'(by decide), batch22[30]'(by decide), batch28[43]'(by decide), batch29[13]'(by decide),
  batch30[50]'(by decide), batch32[8]'(by decide), batch33[56]'(by decide), batch34[24]'(by decide), batch34[57]'(by decide), batch37[20]'(by decide),
  batch37[51]'(by decide), batch39[60]'(by decide), batch39[61]'(by decide), batch40[3]'(by decide), batch54[6]'(by decide), batch57[57]'(by decide),
  batch58[5]'(by decide), batch82[24]'(by decide), batch93[51]'(by decide)
]
  ears := #[]
  accepted := localKeys262.contains
  exactCore := true

private def localIndex262 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17910149431831, 3, [5, 6, 7, 9], 25⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨22300679225879, 3, [5, 7, 8, 9], 15⟩, ⟨26699799478807, 3, [0, 4, 8], 17⟩, ⟨26701946962455, 3, [0, 5, 8], 15⟩,
  ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17902649754135, 3, [0, 1, 4, 5], 21⟩, ⟨17905854726679, 3, [3, 4, 5, 7], 31⟩, ⟨17905870979607, 2, [0, 5, 6, 7, 9], 21⟩, ⟨17905887756823, 3, [5, 7, 8, 9], 39⟩, ⟨17908001686039, 3, [4, 5, 7, 9], 31⟩,
  ⟨17910165946903, 2, [0, 1, 4, 6, 7], 20⟩, ⟨17914444136983, 3, [5, 6, 7, 9], 31⟩, ⟨17920886587927, 3, [0, 1, 5, 7], 17⟩, ⟨17927329038871, 3, [0, 1, 5, 7], 25⟩, ⟨18451348865559, 3, [0, 5, 8], 26⟩, ⟨18452388790807, 2, [0, 1, 7, 8, 9], 18⟩,
  ⟨19001071387159, 3, [0, 2, 5, 7], 21⟩, ⟨19002144604695, 2, [0, 2, 5, 7, 9], 17⟩, ⟨20100582752791, 3, [0, 5, 7], 17⟩, ⟨20100615782935, 3, [0, 2, 8, 9], 18⟩, ⟨20101656232471, 2, [0, 4, 7, 8, 9], 16⟩, ⟨22299639562775, 3, [0, 2, 5, 7], 25⟩,
  ⟨22303900713495, 3, [5, 7, 8], 19⟩, ⟨26698726261271, 2, [5, 6, 7, 8, 9], 14⟩, ⟨26698759291415, 3, [5, 6, 8, 9], 17⟩, ⟨26714832126487, 2, [0, 2, 7, 8, 9], 14⟩, ⟨17902650278423, 2, [4, 5, 7, 8, 9], 26⟩, ⟨17904780984855, 3, [0, 5, 7, 9], 23⟩,
  ⟨17904797237783, 3, [0, 4, 9], 26⟩, ⟨22300679488023, 3, [5, 7, 8, 9], 19⟩, ⟨17904814277143, 3, [0, 5, 7, 9], 27⟩
]

private theorem localIndexSound262 : checkSeedIndex localPlan262 localIndex262 = true :=
  index_of_summary_map localPlan262 (by decide +kernel)

private def localTags262 : Array Nat :=
  #[
  4022860717232131899340382847367440085295850725666455571, 4118643150060188369397880024461018158318339356869197867, 4118643150060188369397556852783704567111199359908905007, 3927078284404074068174833527173759959733062244858462255,
  4022860717232131920520085147630131537926704929752940586, 3735507572652208844870415499791534127096499523392831531, 3831295942452943335988215597527523206635794111761285160, 4501768496800599000376152045404252704793973039079227433,
  3160818821779622329021435850791886893609983432206520324, 393953149144888743666332500391310429734360978548037451810, 394144714010723253359200653369584372825654894973126053890, 4501768496800599000376152045404177440928889922658635793,
  4118643150060188369397556852765570642922647306989670404, 2969248110029142714403239986520487109415708724671283247, 393186891143630734350806800986812004833508306053786697760, 3927078284404074068174510350563953649944489787649953822,
  4022860717232131920520085068399551301155976093360652330, 2496291656605547257231106302306156632750663558358827051, 394527843650957853281243676791670935541549043935699009567, 1403345749156941598342947689957962779070485
]

private theorem localCoverage262 :
    indexedCliqueCoverage localPlan262 localIndex262 17902632976919 34977393426967 localTags262 = true := by decide +kernel

theorem localCovered262 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902632976919 x) (upper : packedSubset x 34977393426967)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan262 localIndex262 localIndexSound262
    localCoverage262 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows262 kept (equal rfl ▸ correct) noClique

private def localKeys263 : List Nat := [17902632722967, 17902632985111, 17902649500183, 17902699831831, 17904780206615, 17911222657559, 17911289766423, 17919812592151, 17919812854295, 17919879701015, 17928402526743, 26698725745175, 26698792854039]

private def localRows263 : List LiftReceipt := [liftRows123[21]'(by decide), liftRows124[0]'(by decide), liftRows123[31]'(by decide), liftRows123[27]'(by decide), liftRows123[26]'(by decide), liftRows123[24]'(by decide), liftRows123[30]'(by decide), liftRows123[23]'(by decide), liftRows124[1]'(by decide), liftRows123[29]'(by decide), liftRows123[25]'(by decide), liftRows123[22]'(by decide), liftRows123[28]'(by decide)]

private theorem alignedRows263 :
    localRows263.map (fun row => row.record.core) = localKeys263 := by rfl

private def localPlan263 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[30]'(by decide), batch0[34]'(by decide), batch0[51]'(by decide), batch1[15]'(by decide), batch1[24]'(by decide), batch1[26]'(by decide),
  batch1[31]'(by decide), batch1[33]'(by decide), batch14[22]'(by decide), batch15[61]'(by decide), batch18[56]'(by decide), batch19[25]'(by decide),
  batch20[0]'(by decide), batch20[25]'(by decide), batch21[55]'(by decide), batch28[30]'(by decide), batch29[9]'(by decide), batch32[8]'(by decide),
  batch32[13]'(by decide), batch32[15]'(by decide), batch32[25]'(by decide), batch32[44]'(by decide), batch32[52]'(by decide), batch33[53]'(by decide),
  batch34[18]'(by decide), batch34[54]'(by decide), batch37[11]'(by decide), batch37[37]'(by decide), batch40[2]'(by decide), batch54[0]'(by decide),
  batch55[10]'(by decide), batch57[11]'(by decide), batch58[3]'(by decide), batch58[17]'(by decide), batch61[60]'(by decide), batch63[62]'(by decide),
  batch82[19]'(by decide), batch86[42]'(by decide), batch86[48]'(by decide)
]
  ears := #[]
  accepted := localKeys263.contains
  exactCore := true

private def localIndex263 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901592535575, 2, [0, 1, 3, 4, 6], 23⟩, ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17905853948439, 3, [0, 1, 4, 7], 22⟩, ⟨19001070608919, 3, [0, 4, 8], 17⟩, ⟨22299672592919, 2, [0, 2, 6, 7, 8], 14⟩, ⟨22300679225879, 3, [5, 7, 8, 9], 15⟩,
  ⟨26699799478807, 3, [0, 4, 8], 17⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17902633247255, 2, [0, 1, 3, 4, 5], 26⟩, ⟨17903706726935, 3, [0, 1, 4], 24⟩, ⟨17905937826327, 3, [0, 6, 9], 26⟩, ⟨17908068532759, 3, [0, 6, 9], 26⟩,
  ⟨17910149177879, 3, [0, 4, 9], 24⟩, ⟨17910165692951, 3, [0, 1, 4, 6], 30⟩, ⟨17918755627543, 2, [1, 4, 5, 6, 7], 19⟩, ⟨18451331572247, 3, [0, 4, 8], 23⟩, ⟨18452388536855, 2, [0, 1, 7, 8, 9], 18⟩, ⟨19002144604695, 2, [0, 2, 5, 7, 9], 17⟩,
  ⟨19002161119767, 3, [4, 5, 9], 19⟩, ⟨19002211451415, 2, [3, 6, 7, 8, 9], 17⟩, ⟨19004291826199, 3, [0, 3, 7, 9], 33⟩, ⟨19010734277143, 3, [3, 7, 8, 9], 27⟩, ⟨19019324211735, 3, [3, 7, 8, 9], 21⟩, ⟨20100582498839, 3, [0, 4, 8], 21⟩,
  ⟨20100599013911, 3, [0, 1, 4], 19⟩, ⟨20101655978519, 3, [4, 6, 7, 9], 22⟩, ⟨22299622269463, 3, [0, 7, 8], 16⟩, ⟨22301752975895, 3, [4, 7, 8], 16⟩, ⟨26714831872535, 2, [0, 4, 7, 8], 14⟩, ⟨17902649762327, 2, [0, 1, 4, 5, 6], 26⟩,
  ⟨17902716609047, 3, [4, 6, 8, 9], 22⟩, ⟨17903790350871, 3, [0, 4, 9], 24⟩, ⟨17904796983831, 3, [0, 4, 9], 24⟩, ⟨17904847315479, 3, [0, 4, 6, 9], 22⟩, ⟨17913370141207, 3, [0, 4, 7, 9], 21⟩, ⟨17921960075799, 3, [0, 4, 7, 9], 22⟩,
  ⟨22300679234071, 2, [4, 5, 7, 8, 9], 16⟩, ⟨26698726007319, 2, [4, 6, 7, 8, 9], 15⟩, ⟨26698742522391, 2, [0, 4, 6, 8, 9], 15⟩
]

private theorem localIndexSound263 : checkSeedIndex localPlan263 localIndex263 = true :=
  index_of_summary_map localPlan263 (by decide +kernel)

private def localTags263 : Array Nat :=
  #[
  3927078284404074068174510350563953649944489787382759442, 4022860717232131920514891583124622907898379868178153514, 4022860717232131899340706023982082116813284930801827883, 4118643150060188369397879945235273551042769337422118955,
  3831295851486814617344305270820034462745820906740187183, 392516456498163738153678417017849420109112159320943493161, 392702051038509124163454377884921457248979712958925897759, 394719374992951844975121198500566120684804424825423728665,
  394719374992483529325952055414593870601078791718921310227, 3065036388862362878196100921285703182198641364766298131, 394048937423812554461305099645765128887151978754840068129, 393091092634843572202426853209231453522309721043311136783,
  4022860717232131899340382847367440085295850725666455571, 4118643150060188369397879945230437810870822802153209899, 395102493031561028632638836694066758275248486881781612591, 4104
]

private theorem localCoverage263 :
    indexedCliqueCoverage localPlan263 localIndex263 17902632722967 34977393435159 localTags263 = true := by decide +kernel

theorem localCovered263 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902632722967 x) (upper : packedSubset x 34977393435159)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan263 localIndex263 localIndexSound263
    localCoverage263 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows263 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8

namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys264 : List Nat := [17902632714807, 17902632976951, 17902633239095, 17902633501239, 17902649492023, 17902666269239, 17902666793527, 17902699823671, 17904780198455, 17904796975671, 17906927682103, 17909075165751, 17911222649399, 17911256203831, 17919812583991, 17919812846135, 17919813108279, 17919813370423, 17924107551287, 17928402518583, 26698725737015, 26698742514231]

private def localRows264 : List LiftReceipt := [liftRows124[2]'(by decide), liftRows124[20]'(by decide), liftRows124[17]'(by decide), liftRows124[22]'(by decide), liftRows124[14]'(by decide), liftRows124[12]'(by decide), liftRows124[19]'(by decide), liftRows124[11]'(by decide), liftRows124[9]'(by decide), liftRows124[16]'(by decide), liftRows124[7]'(by decide), liftRows124[10]'(by decide), liftRows124[5]'(by decide), liftRows124[13]'(by decide), liftRows124[4]'(by decide), liftRows124[21]'(by decide), liftRows124[18]'(by decide), liftRows124[23]'(by decide), liftRows124[8]'(by decide), liftRows124[6]'(by decide), liftRows124[3]'(by decide), liftRows124[15]'(by decide)]

private theorem alignedRows264 :
    localRows264.map (fun row => row.record.core) = localKeys264 := by rfl

private def localPlan264 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[34]'(by decide), batch0[54]'(by decide), batch1[0]'(by decide), batch1[24]'(by decide), batch1[26]'(by decide), batch1[31]'(by decide),
  batch1[32]'(by decide), batch1[33]'(by decide), batch9[24]'(by decide), batch14[57]'(by decide), batch17[9]'(by decide), batch17[56]'(by decide),
  batch18[23]'(by decide), batch18[48]'(by decide), batch20[20]'(by decide), batch21[10]'(by decide), batch21[50]'(by decide), batch28[43]'(by decide),
  batch28[57]'(by decide), batch29[4]'(by decide), batch29[13]'(by decide), batch29[14]'(by decide), batch29[18]'(by decide), batch29[19]'(by decide),
  batch29[58]'(by decide), batch30[5]'(by decide), batch30[50]'(by decide), batch31[10]'(by decide), batch31[28]'(by decide), batch31[63]'(by decide),
  batch33[49]'(by decide), batch33[56]'(by decide), batch34[24]'(by decide), batch34[27]'(by decide), batch34[47]'(by decide), batch37[6]'(by decide),
  batch37[20]'(by decide), batch37[57]'(by decide), batch39[60]'(by decide), batch39[61]'(by decide), batch40[3]'(by decide), batch40[7]'(by decide),
  batch46[18]'(by decide), batch47[30]'(by decide), batch53[62]'(by decide), batch54[3]'(by decide), batch54[34]'(by decide), batch55[8]'(by decide),
  batch55[12]'(by decide), batch55[16]'(by decide), batch56[34]'(by decide), batch56[49]'(by decide), batch57[54]'(by decide), batch57[56]'(by decide),
  batch58[5]'(by decide), batch58[9]'(by decide), batch58[15]'(by decide), batch58[57]'(by decide), batch59[23]'(by decide), batch59[28]'(by decide),
  batch60[50]'(by decide), batch61[23]'(by decide), batch61[33]'(by decide), batch61[58]'(by decide), batch62[46]'(by decide), batch63[46]'(by decide),
  batch63[61]'(by decide), batch73[4]'(by decide), batch73[20]'(by decide), batch81[31]'(by decide), batch82[22]'(by decide), batch86[41]'(by decide),
  batch86[50]'(by decide), batch92[51]'(by decide), batch92[63]'(by decide)
]
  ears := #[]
  accepted := localKeys264.contains
  exactCore := true

private def localIndex264 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17910149431831, 3, [5, 6, 7, 9], 25⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨22299672592919, 2, [0, 2, 6, 7, 8], 14⟩, ⟨22300679225879, 3, [5, 7, 8, 9], 15⟩, ⟨26699799478807, 3, [0, 4, 8], 17⟩,
  ⟨26701946962455, 3, [0, 5, 8], 15⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17901626606135, 2, [0, 3, 4, 5, 6], 23⟩, ⟨17902683046423, 3, [5, 6, 8, 9], 21⟩, ⟨17903807119895, 3, [0, 6, 9], 26⟩, ⟨17905854202423, 3, [0, 5, 7, 9], 39⟩,
  ⟨17905870717495, 3, [1, 5, 6, 9], 34⟩, ⟨17905921049143, 3, [0, 6, 9], 24⟩, ⟨17910165684791, 3, [0, 1, 6, 9], 29⟩, ⟨17914443874871, 3, [0, 3, 4, 7], 21⟩, ⟨17918755619383, 3, [0, 4, 7], 26⟩, ⟨18451348865559, 3, [0, 5, 8], 26⟩,
  ⟨18451415450135, 3, [0, 6, 8], 24⟩, ⟨18452388528695, 3, [1, 7, 8, 9], 17⟩, ⟨18452388790807, 2, [0, 1, 7, 8, 9], 18⟩, ⟨18452389052951, 2, [0, 1, 7, 8, 9], 18⟩, ⟨18452422083095, 2, [0, 1, 7, 8, 9], 18⟩, ⟨18452455637527, 2, [1, 6, 7, 8, 9], 18⟩,
  ⟨18460978463255, 2, [0, 1, 7, 8, 9], 18⟩, ⟨18469568397847, 2, [0, 1, 7, 8, 9], 18⟩, ⟨19001071387159, 3, [0, 2, 5, 7], 21⟩, ⟨19001087377975, 3, [0, 8, 9], 19⟩, ⟨19001137709623, 3, [0, 6, 8], 26⟩, ⟨19002144342583, 2, [0, 3, 7, 8, 9], 17⟩,
  ⟨20100582490679, 3, [1, 4, 8], 17⟩, ⟨20100582752791, 3, [0, 5, 7], 17⟩, ⟨20100615782935, 3, [0, 2, 8, 9], 18⟩, ⟨20100649337399, 3, [0, 4, 6], 24⟩, ⟨20101655970359, 3, [4, 7, 8, 9], 25⟩, ⟨22299622261303, 3, [1, 4, 8], 21⟩,
  ⟨22299639562775, 3, [0, 2, 5, 7], 25⟩, ⟨22306047934999, 3, [5, 7, 9], 23⟩, ⟨26698726261271, 2, [5, 6, 7, 8, 9], 14⟩, ⟨26698759291415, 3, [5, 6, 8, 9], 17⟩, ⟨26714832126487, 2, [0, 2, 7, 8, 9], 14⟩, ⟨26715905606167, 2, [5, 6, 7, 8, 9], 14⟩,
  ⟨17901576536631, 2, [0, 1, 3, 4, 5], 26⟩, ⟨17901609828919, 2, [0, 1, 3, 5, 6], 25⟩, ⟨17902649754167, 3, [0, 1, 4, 9], 22⟩, ⟨17902650016311, 3, [0, 1, 5, 9], 21⟩, ⟨17902666531383, 3, [0, 1, 5, 9], 16⟩, ⟨17902716600887, 3, [0, 1, 6, 9], 21⟩,
  ⟨17902733378103, 3, [5, 6, 8, 9], 17⟩, ⟨17902750155287, 2, [4, 5, 6, 8, 9], 24⟩, ⟨17903707243063, 3, [0, 4, 5, 9], 25⟩, ⟨17903723758135, 3, [1, 4, 5], 26⟩, ⟨17904780460599, 3, [0, 4, 7, 9], 17⟩, ⟨17904780722743, 3, [0, 5, 7, 9], 23⟩,
  ⟨17904797237783, 3, [0, 4, 9], 26⟩, ⟨17904813752887, 3, [0, 5, 6, 9], 28⟩, ⟨17904847307319, 2, [0, 1, 6, 7, 9], 23⟩, ⟨17905888018999, 2, [0, 3, 5, 6, 7], 22⟩, ⟨17906928206391, 3, [0, 5, 7, 9], 23⟩, ⟨17906961236535, 3, [0, 3, 5, 6], 29⟩,
  ⟨17910249570871, 3, [0, 6, 9], 24⟩, ⟨17911222911543, 3, [0, 4, 7, 9], 24⟩, ⟨17911289758263, 3, [6, 7, 8, 9], 16⟩, ⟨17913370133047, 3, [0, 4, 7, 9], 24⟩, ⟨17918805951031, 3, [6, 7, 8, 9], 30⟩, ⟨17920886587959, 3, [0, 4, 5, 7], 23⟩,
  ⟨17921960067639, 3, [0, 1, 7, 9], 27⟩, ⟨18452405305911, 3, [1, 7, 8, 9], 21⟩, ⟨18456683495991, 3, [1, 7, 8, 9], 26⟩, ⟨22299606270519, 3, [0, 4, 5, 7], 19⟩, ⟨22300679225911, 3, [0, 1, 7, 9], 19⟩, ⟨26698725999159, 3, [0, 4, 8, 9], 22⟩,
  ⟨26698792845879, 3, [0, 1, 8, 9], 17⟩, ⟨17902667055671, 3, [0, 1, 5, 9], 19⟩, ⟨17902683308599, 2, [0, 1, 5, 6, 9], 26⟩
]

private theorem localIndexSound264 : checkSeedIndex localPlan264 localIndex264 = true :=
  index_of_summary_map localPlan264 (by decide +kernel)

private def localTags264 : Array Nat :=
  #[
  3927078284404074068174510350563953649944489787382759442, 3831295942720552257196396327700942267474830773621293098, 3831295851488205712912351644608205040222451276211421225, 3927078284405464483172952732259146581280977996917375017,
  3831295851486814638570416967692559261954043768403066922, 3927078284405479455597097253551538951316960921009127465, 3256601254609068512368962248031664053140809335280697386, 398641612783087028599826930650611990288218197382148915239,
  395581451963730022238177865092682327717658684397644222527, 4022860717232131899340382847367440086459204572962623517, 3927078284404074089603443296185592139057951448027299883, 3065036388863767223591887692565968770273645571631611946,
  395102539801152184827667523195575663248525154486832988193, 395389938250720419541076433682171090143591287376423555094, 3927078284404074068174510350564029743926302991063584797, 3065036388862362878248024048360092488608139250231152688,
  394910980780765306225914021618159151618200977687267377185, 4118643150060188369397556847851211905024644548226191427, 3160818821781011361715899673822908873970258461038280751, 397592815823777655664780057489375783518472061320914931759,
  4022860717232131899340382847367440085295850725666459697, 4118643150060188369397880341385757639611409063148978219, 2969248200993900414424328760569590602056972542560043055, 395389888560356073391531664074274385056420718281136078880,
  3160818821779622307883595102060473845718601575208914973, 3065036388862362857052744228615691139562199991395094573, 395102536878148921054897428258236828643946552991550668833, 394240506674107394094969772669208966865073234179919384596,
  394240506674107387948624711902014531934792891844845572157, 3927078284404074068174510350563953651090391954194501697, 2400510685881249599904143200696651298500657377111310378, 2969248110027757084937444765631898295469486693614026778,
  395581498732518341418622758174267653341712709317182947360, 394815199810220804243050271991274646527515424420281978906, 3831295851486814617343983044943417663364864374787346452, 1408109702295260847383469151382583144747081
]

private theorem localCoverage264 :
    indexedCliqueCoverage localPlan264 localIndex264 17902632714807 34977393426999 localTags264 = true := by decide +kernel

theorem localCovered264 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902632714807 x) (upper : packedSubset x 34977393426999)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan264 localIndex264 localIndexSound264
    localCoverage264 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows264 kept (equal rfl ▸ correct) noClique

private def localKeys265 : List Nat := [17902632722999, 17902699831863, 17911222657591, 17919812592183, 17928402526775]

private def localRows265 : List LiftReceipt := [liftRows124[24]'(by decide), liftRows124[28]'(by decide), liftRows124[26]'(by decide), liftRows124[25]'(by decide), liftRows124[27]'(by decide)]

private theorem alignedRows265 :
    localRows265.map (fun row => row.record.core) = localKeys265 := by rfl

private def localPlan265 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[30]'(by decide), batch0[34]'(by decide), batch0[51]'(by decide), batch1[24]'(by decide), batch1[33]'(by decide), batch3[5]'(by decide),
  batch14[22]'(by decide), batch15[61]'(by decide), batch17[56]'(by decide), batch18[23]'(by decide), batch18[48]'(by decide), batch20[0]'(by decide),
  batch29[9]'(by decide), batch31[28]'(by decide), batch31[63]'(by decide), batch33[53]'(by decide), batch34[27]'(by decide), batch34[47]'(by decide),
  batch40[2]'(by decide), batch46[8]'(by decide), batch53[53]'(by decide), batch57[8]'(by decide), batch57[49]'(by decide), batch60[48]'(by decide),
  batch62[46]'(by decide), batch82[19]'(by decide), batch86[33]'(by decide), batch93[8]'(by decide)
]
  ears := #[]
  accepted := localKeys265.contains
  exactCore := true

private def localIndex265 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901592535575, 2, [0, 1, 3, 4, 6], 23⟩, ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17905853948439, 3, [0, 1, 4, 7], 22⟩, ⟨22299672592919, 2, [0, 2, 6, 7, 8], 14⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17901559243319, 3, [0, 1, 4, 5], 17⟩,
  ⟨17902633247255, 2, [0, 1, 3, 4, 5], 26⟩, ⟨17903706726935, 3, [0, 1, 4], 24⟩, ⟨17905854202423, 3, [0, 5, 7, 9], 39⟩, ⟨17905870717495, 3, [1, 5, 6, 9], 34⟩, ⟨17905921049143, 3, [0, 6, 9], 24⟩, ⟨17910149177879, 3, [0, 4, 9], 24⟩,
  ⟨18452388536855, 2, [0, 1, 7, 8, 9], 18⟩, ⟨19001137709623, 3, [0, 6, 8], 26⟩, ⟨19002144342583, 2, [0, 3, 7, 8, 9], 17⟩, ⟨20100582498839, 3, [0, 4, 8], 21⟩, ⟨20100649337399, 3, [0, 4, 6], 24⟩, ⟨20101655970359, 3, [4, 7, 8, 9], 25⟩,
  ⟨26714831872535, 2, [0, 4, 7, 8], 14⟩, ⟨17901576020535, 2, [0, 1, 4, 5, 6], 26⟩, ⟨17902649500215, 3, [0, 1, 4, 9], 22⟩, ⟨17903773573687, 3, [0, 1, 4, 9], 30⟩, ⟨17904780206647, 3, [0, 1, 4, 9], 30⟩, ⟨17910216024631, 3, [0, 1, 3, 4], 16⟩,
  ⟨17918805951031, 3, [6, 7, 8, 9], 30⟩, ⟨22300679234071, 2, [4, 5, 7, 8, 9], 16⟩, ⟨26698725745207, 3, [0, 1, 8, 9], 17⟩, ⟨17902716609079, 2, [0, 1, 4, 6, 9], 25⟩
]

private theorem localIndexSound265 : checkSeedIndex localPlan265 localIndex265 = true :=
  index_of_summary_map localPlan265 (by decide +kernel)

private def localTags265 : Array Nat :=
  #[
  3927078284404074068174510350563953649944489787382759442, 4022860717232131920494123267190600217816946382734032938, 4022860717232131899340705707059760505621968665858474027, 4118643150060188369397879628314160865671067731718242347,
  3256601254607680160296345789338143715663853335246798895, 394623605713327697659601001017706403604857717299599638567, 393474235519246816158665172907422298127484764731442921506, 394910963242167223488790322867233747126273456488841875480,
  3831295851486814617343983044943342565509482891375415296, 393761595970932129546620090196855288156917987213417185321, 1395859635735785954645651876721767146590222
]

private theorem localCoverage265 :
    indexedCliqueCoverage localPlan265 localIndex265 17902632722999 34977393435191 localTags265 = true := by decide +kernel

theorem localCovered265 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902632722999 x) (upper : packedSubset x 34977393435191)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan265 localIndex265 localIndexSound265
    localCoverage265 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows265 kept (equal rfl ▸ correct) noClique

private def localKeys266 : List Nat := [17902632714783, 17902632722975, 17902649491999, 17902666269215, 17902699823647, 17902699831839, 17904780198431, 17906927682079, 17919812583967, 17919812592159, 18452388528671, 18454536012319, 26698725736991, 26698742514207]

private def localRows266 : List LiftReceipt := [liftRows124[29]'(by decide), liftRows125[8]'(by decide), liftRows125[6]'(by decide), liftRows125[5]'(by decide), liftRows125[4]'(by decide), liftRows125[10]'(by decide), liftRows125[2]'(by decide), liftRows125[1]'(by decide), liftRows125[0]'(by decide), liftRows125[9]'(by decide), liftRows124[31]'(by decide), liftRows125[3]'(by decide), liftRows124[30]'(by decide), liftRows125[7]'(by decide)]

private theorem alignedRows266 :
    localRows266.map (fun row => row.record.core) = localKeys266 := by rfl

private def localPlan266 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[30]'(by decide), batch0[34]'(by decide), batch0[51]'(by decide), batch1[0]'(by decide), batch1[24]'(by decide), batch1[26]'(by decide),
  batch1[31]'(by decide), batch1[32]'(by decide), batch9[63]'(by decide), batch14[14]'(by decide), batch14[19]'(by decide), batch15[61]'(by decide),
  batch17[55]'(by decide), batch18[35]'(by decide), batch18[47]'(by decide), batch19[13]'(by decide), batch19[14]'(by decide), batch19[38]'(by decide),
  batch20[19]'(by decide), batch20[35]'(by decide), batch20[57]'(by decide), batch21[49]'(by decide), batch22[21]'(by decide), batch29[9]'(by decide),
  batch29[13]'(by decide), batch29[18]'(by decide), batch29[19]'(by decide), batch30[5]'(by decide), batch30[44]'(by decide), batch31[9]'(by decide),
  batch31[22]'(by decide), batch31[27]'(by decide), batch31[62]'(by decide), batch32[25]'(by decide), batch32[37]'(by decide), batch32[52]'(by decide),
  batch33[48]'(by decide), batch34[24]'(by decide), batch34[26]'(by decide), batch34[46]'(by decide), batch37[5]'(by decide), batch37[17]'(by decide),
  batch37[33]'(by decide), batch37[43]'(by decide), batch37[62]'(by decide), batch38[63]'(by decide), batch39[33]'(by decide), batch39[39]'(by decide),
  batch40[7]'(by decide), batch40[38]'(by decide), batch53[52]'(by decide), batch53[61]'(by decide), batch54[0]'(by decide), batch54[33]'(by decide),
  batch54[49]'(by decide), batch55[7]'(by decide), batch57[2]'(by decide), batch57[7]'(by decide), batch57[48]'(by decide), batch57[53]'(by decide),
  batch58[1]'(by decide), batch58[8]'(by decide), batch58[14]'(by decide), batch62[48]'(by decide), batch63[25]'(by decide), batch63[60]'(by decide),
  batch73[3]'(by decide), batch73[19]'(by decide), batch76[8]'(by decide), batch78[8]'(by decide), batch82[19]'(by decide), batch82[21]'(by decide),
  batch92[62]'(by decide)
]
  ears := #[]
  accepted := localKeys266.contains
  exactCore := true

private def localIndex266 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901592535575, 2, [0, 1, 3, 4, 6], 23⟩, ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17905853948439, 3, [0, 1, 4, 7], 22⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨22299672592919, 2, [0, 2, 6, 7, 8], 14⟩, ⟨22300679225879, 3, [5, 7, 8, 9], 15⟩,
  ⟨26699799478807, 3, [0, 4, 8], 17⟩, ⟨26701946962455, 3, [0, 5, 8], 15⟩, ⟨17901659636255, 2, [0, 1, 3, 4, 6], 23⟩, ⟨17902632976927, 3, [0, 1, 4, 5], 17⟩, ⟨17902633239071, 2, [0, 1, 3, 4, 5], 26⟩, ⟨17903706726935, 3, [0, 1, 4], 24⟩,
  ⟨17905854202399, 2, [0, 1, 4, 5, 7], 21⟩, ⟨17905887494687, 3, [1, 5, 9], 26⟩, ⟨17905921049119, 3, [1, 6, 9], 26⟩, ⟨17906944459287, 3, [0, 5, 6], 23⟩, ⟨17908001423903, 3, [1, 7, 9], 15⟩, ⟨17910148915743, 3, [0, 1, 2, 9], 22⟩,
  ⟨17910165684767, 3, [0, 1, 6], 23⟩, ⟨17910216016415, 3, [0, 1, 2, 9], 22⟩, ⟨17911222649375, 3, [0, 1, 2, 9], 22⟩, ⟨17918755619359, 2, [0, 1, 4, 7, 9], 19⟩, ⟨17923033809439, 3, [1, 7, 9], 24⟩, ⟨18452388536855, 2, [0, 1, 7, 8, 9], 18⟩,
  ⟨18452388790807, 2, [0, 1, 7, 8, 9], 18⟩, ⟨18452422083095, 2, [0, 1, 7, 8, 9], 18⟩, ⟨18452455637527, 2, [1, 6, 7, 8, 9], 18⟩, ⟨18469568397847, 2, [0, 1, 7, 8, 9], 18⟩, ⟨19001070862879, 3, [1, 7, 8], 25⟩, ⟨19001087377951, 3, [1, 6, 8], 19⟩,
  ⟨19001104155167, 3, [1, 5, 8], 21⟩, ⟨19001137709599, 3, [1, 6, 8], 26⟩, ⟨19002144342559, 3, [1, 5, 9], 17⟩, ⟨19004291826199, 3, [0, 3, 7, 9], 33⟩, ⟨19006439309847, 3, [0, 3, 5, 9], 25⟩, ⟨19019324211735, 3, [3, 7, 8, 9], 21⟩,
  ⟨20100582490655, 3, [1, 4, 8], 21⟩, ⟨20100615782935, 3, [0, 2, 8, 9], 18⟩, ⟨20100649337375, 3, [1, 4, 6], 24⟩, ⟨20101655970335, 3, [0, 1, 9], 24⟩, ⟨22299622261279, 3, [1, 4, 8], 25⟩, ⟨22299639038495, 3, [1, 8, 9], 16⟩,
  ⟨22301752967711, 3, [1, 4, 7], 19⟩, ⟨22303900451359, 2, [0, 1, 3, 4, 5], 15⟩, ⟨22316785353247, 2, [0, 1, 2, 7, 9], 15⟩, ⟨26697652003359, 2, [0, 1, 2, 8, 9], 14⟩, ⟨26697685549599, 2, [0, 1, 2, 8, 9], 14⟩, ⟨26697719104031, 2, [0, 1, 2, 8, 9], 14⟩,
  ⟨26715905606167, 2, [5, 6, 7, 8, 9], 14⟩, ⟨26973603643927, 3, [0, 4, 9], 17⟩, ⟨17902649500191, 3, [0, 1, 4, 9], 22⟩, ⟨17902649754143, 3, [0, 1, 4, 9], 22⟩, ⟨17902649762327, 2, [0, 1, 4, 5, 6], 26⟩, ⟨17902666531359, 3, [0, 1, 5, 9], 21⟩,
  ⟨17902683046431, 3, [0, 1, 6, 9], 22⟩, ⟨17902716600863, 2, [0, 1, 4, 6, 9], 24⟩, ⟨17903756788255, 3, [1, 6, 9], 26⟩, ⟨17903773573663, 3, [0, 1, 9], 24⟩, ⟨17904780206623, 3, [0, 1, 9], 24⟩, ⟨17904780460575, 2, [0, 1, 4, 7, 9], 23⟩,
  ⟨17904796975647, 3, [1, 4, 9], 15⟩, ⟨17904813752863, 2, [0, 1, 6, 7, 9], 23⟩, ⟨17904847307295, 2, [0, 1, 6, 7, 9], 23⟩, ⟨17918805959199, 3, [6, 7, 8, 9], 30⟩, ⟨17919879692831, 3, [6, 7, 8, 9], 30⟩, ⟨17921960067615, 3, [0, 1, 9], 24⟩,
  ⟨18452405305887, 3, [1, 2, 4, 9], 24⟩, ⟨18456683495967, 3, [1, 2, 7, 9], 33⟩, ⟨19002144350743, 1, [], 20⟩, ⟨19551900156439, 3, [1, 9], 25⟩, ⟨22300679234071, 2, [4, 5, 7, 8, 9], 16⟩, ⟨22300679225887, 2, [0, 1, 2, 7, 9], 16⟩,
  ⟨17902683308575, 2, [0, 1, 5, 6, 9], 26⟩
]

private theorem localIndexSound266 : checkSeedIndex localPlan266 localIndex266 = true :=
  index_of_summary_map localPlan266 (by decide +kernel)

private def localTags266 : Array Nat :=
  #[
  3160818821779622307883271846162057882137265992555626500, 3837272023138601007297123513880843786001061023859540002, 4022860717232131920790086168896430685085661709285851177, 3831295851486814638549647621803303276892227110796460075,
  3071006714306917057615132023944218706659086432310263849, 395485673916255686263700571539224775155414777488388259873, 3166787686569955585224831918251747767237319604755300392, 398742218171518986137919253174923468919121873574048497698,
  4501768496800599000376152045404177440928872420668084246, 3065036388863769265291277949837537157964777798202822703, 395198328079317770307048691278661429567631873500336226337, 3256601254607680139049144347902873624787430877836808217,
  394336341720860579117279115229949461457270544521895608359, 392899618291255949629758388414700364407448136131625816082, 397491077680833649195639181918541511131392371017690583080, 3256601254607680139049144342970379948131922358444757005,
  394623629097866809690566664101046494400399550926524252199, 397975939709127947322984972506304967512479882346442264596, 1730058502147905798942515995790147454504257391385186305, 4022860717232131899340382847367440085295850725666455571,
  4118643150060188369397880499889230922679007407791603755, 3160818821781027014642470553864780183436488279499538479, 394527852511112203439901666339089543698076942508161957922, 397880163122996362675487250549661340954776792448883560511,
  3735507572652208823695905100241729135252990635016196151, 396539220664206630706824544301021676456933247138644164648, 92166171423144576546039342175460187732445704753188
]

private theorem localCoverage266 :
    indexedCliqueCoverage localPlan266 localIndex266 17902632714767 34977393435199 localTags266 = true := by decide +kernel

theorem localCovered266 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902632714767 x) (upper : packedSubset x 34977393435199)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan266 localIndex266 localIndexSound266
    localCoverage266 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows266 kept (equal rfl ▸ correct) noClique

private def localKeys267 : List Nat := []

private def localRows267 : List LiftReceipt := []

private theorem alignedRows267 :
    localRows267.map (fun row => row.record.core) = localKeys267 := by rfl

private def localPlan267 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  
]
  ears := #[]
  accepted := localKeys267.contains
  exactCore := true

private def localIndex267 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound267 : checkSeedIndex localPlan267 localIndex267 = true :=
  index_of_summary_map localPlan267 (by decide +kernel)

private def localTags267 : Array Nat :=
  #[
  46
]

private theorem localCoverage267 :
    indexedCliqueCoverage localPlan267 localIndex267 17902632715015 34977393435431 localTags267 = true := by decide +kernel

theorem localCovered267 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902632715015 x) (upper : packedSubset x 34977393435431)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan267 localIndex267 localIndexSound267
    localCoverage267 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows267 kept (equal rfl ▸ correct) noClique

private def localKeys268 : List Nat := [17902632715031, 17902632977175, 17902633239319, 17902649492247, 17902666269463, 17902666531607, 17902666793751, 17902699823895, 17904780198679, 17904780460823, 17904813753111, 17904814015255, 17906927682327, 17911222649623, 17911222911767, 17911256204055, 17911256466199, 17913370133271, 17913370395415, 17913403687703, 17913403949847, 17919812584215, 17919813108503, 17924107551511, 17928402518807, 26698725737239, 26698742514455]

private def localRows268 : List LiftReceipt := [liftRows125[11]'(by decide), liftRows125[30]'(by decide), liftRows125[27]'(by decide), liftRows125[25]'(by decide), liftRows125[21]'(by decide), liftRows126[2]'(by decide), liftRows125[29]'(by decide), liftRows125[20]'(by decide), liftRows125[18]'(by decide), liftRows126[0]'(by decide), liftRows125[23]'(by decide), liftRows126[4]'(by decide), liftRows125[16]'(by decide), liftRows125[14]'(by decide), liftRows125[31]'(by decide), liftRows125[22]'(by decide), liftRows126[3]'(by decide), liftRows125[19]'(by decide), liftRows126[1]'(by decide), liftRows125[24]'(by decide), liftRows126[5]'(by decide), liftRows125[13]'(by decide), liftRows125[28]'(by decide), liftRows125[17]'(by decide), liftRows125[15]'(by decide), liftRows125[12]'(by decide), liftRows125[26]'(by decide)]

private theorem alignedRows268 :
    localRows268.map (fun row => row.record.core) = localKeys268 := by rfl

private def localPlan268 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[34]'(by decide), batch0[54]'(by decide), batch1[0]'(by decide), batch1[24]'(by decide), batch1[26]'(by decide), batch1[31]'(by decide),
  batch1[32]'(by decide), batch1[33]'(by decide), batch7[21]'(by decide), batch7[26]'(by decide), batch8[51]'(by decide), batch9[55]'(by decide),
  batch13[61]'(by decide), batch14[61]'(by decide), batch16[4]'(by decide), batch16[43]'(by decide), batch16[63]'(by decide), batch17[58]'(by decide),
  batch18[2]'(by decide), batch18[25]'(by decide), batch18[38]'(by decide), batch18[49]'(by decide), batch19[16]'(by decide), batch20[22]'(by decide),
  batch20[36]'(by decide), batch21[12]'(by decide), batch21[44]'(by decide), batch21[52]'(by decide), batch21[62]'(by decide), batch22[15]'(by decide),
  batch28[43]'(by decide), batch28[48]'(by decide), batch29[6]'(by decide), batch29[13]'(by decide), batch29[14]'(by decide), batch29[18]'(by decide),
  batch29[58]'(by decide), batch29[61]'(by decide), batch30[46]'(by decide), batch31[12]'(by decide), batch32[2]'(by decide), batch33[51]'(by decide),
  batch33[56]'(by decide), batch34[15]'(by decide), batch34[24]'(by decide), batch34[28]'(by decide), batch34[50]'(by decide), batch34[57]'(by decide),
  batch35[3]'(by decide), batch35[34]'(by decide), batch35[48]'(by decide), batch37[8]'(by decide), batch37[20]'(by decide), batch37[46]'(by decide),
  batch37[63]'(by decide), batch39[8]'(by decide), batch39[60]'(by decide), batch39[61]'(by decide), batch40[0]'(by decide), batch47[10]'(by decide),
  batch52[36]'(by decide), batch55[13]'(by decide), batch81[60]'(by decide), batch82[15]'(by decide), batch86[51]'(by decide)
]
  ears := #[]
  accepted := localKeys268.contains
  exactCore := true

private def localIndex268 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17910149431831, 3, [5, 6, 7, 9], 25⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨22299672592919, 2, [0, 2, 6, 7, 8], 14⟩, ⟨22300679225879, 3, [5, 7, 8, 9], 15⟩, ⟨26699799478807, 3, [0, 4, 8], 17⟩,
  ⟨26701946962455, 3, [0, 5, 8], 15⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17901576012567, 3, [1, 5, 6, 9], 26⟩, ⟨17901576274711, 3, [0, 5, 8, 9], 30⟩, ⟨17901609304855, 3, [0, 6, 8, 9], 28⟩, ⟨17901642859287, 3, [0, 6, 8, 9], 30⟩,
  ⟨17902632723223, 2, [0, 1, 3, 4, 9], 28⟩, ⟨17902700347927, 2, [5, 6, 7, 8, 9], 23⟩, ⟨17903706981143, 3, [0, 5, 7, 9], 25⟩, ⟨17903723234071, 3, [0, 8, 9], 32⟩, ⟨17903773565719, 3, [0, 6, 9], 24⟩, ⟨17905854202647, 3, [0, 5, 7, 9], 37⟩,
  ⟨17905854464791, 3, [0, 3, 5, 9], 27⟩, ⟨17905870717719, 3, [0, 5, 6, 9], 37⟩, ⟨17905887494935, 3, [0, 3, 5, 9], 27⟩, ⟨17905921049367, 3, [0, 6, 9], 24⟩, ⟨17908001424151, 3, [0, 3, 7, 9], 33⟩, ⟨17910165685015, 2, [0, 1, 4, 6, 9], 20⟩,
  ⟨17910216016663, 3, [0, 6, 9], 24⟩, ⟨17914443875095, 3, [0, 3, 7, 9], 27⟩, ⟨17918739104535, 3, [0, 5, 7, 9], 33⟩, ⟨17918755619607, 2, [0, 5, 6, 7, 9], 19⟩, ⟨17918805951255, 3, [0, 7, 9], 24⟩, ⟨17920886326039, 3, [0, 7, 9], 17⟩,
  ⟨18451348865559, 3, [0, 5, 8], 26⟩, ⟨18451381895959, 3, [1, 6, 8], 19⟩, ⟨18452388528919, 3, [0, 7, 9], 19⟩, ⟨18452388790807, 2, [0, 1, 7, 8, 9], 18⟩, ⟨18452389052951, 2, [0, 1, 7, 8, 9], 18⟩, ⟨18452422083095, 2, [0, 1, 7, 8, 9], 18⟩,
  ⟨18460978463255, 2, [0, 1, 7, 8, 9], 18⟩, ⟨18468494656279, 3, [0, 7, 9], 21⟩, ⟨19001070863127, 3, [0, 5, 7], 21⟩, ⟨19001087378199, 2, [0, 2, 6, 8, 9], 17⟩, ⟨19002144342807, 3, [0, 3, 5, 9], 25⟩, ⟨20100582490903, 3, [4, 7, 8], 18⟩,
  ⟨20100582752791, 3, [0, 5, 7], 17⟩, ⟨20100599005975, 3, [6, 8, 9], 25⟩, ⟨20100615782935, 3, [0, 2, 8, 9], 18⟩, ⟨20100649337623, 3, [0, 6, 8], 24⟩, ⟨20101655970583, 3, [0, 8, 9], 17⟩, ⟨20101656232471, 2, [0, 4, 7, 8, 9], 16⟩,
  ⟨20102729712407, 2, [0, 1, 6, 7, 9], 16⟩, ⟨20109172163351, 3, [0, 3, 6, 9], 26⟩, ⟨20117762097943, 3, [0, 7, 9], 23⟩, ⟨22299622261527, 3, [4, 5, 8], 23⟩, ⟨22299639562775, 3, [0, 2, 5, 7], 25⟩, ⟨22303900451607, 3, [0, 3, 5, 7], 33⟩,
  ⟨22316785353495, 3, [0, 3, 7, 9], 19⟩, ⟨26697652257559, 3, [5, 8, 9], 16⟩, ⟨26698726261271, 2, [5, 6, 7, 8, 9], 14⟩, ⟨26698759291415, 3, [5, 6, 8, 9], 17⟩, ⟨26714831864599, 3, [0, 8, 9], 19⟩, ⟨17901593314071, 3, [0, 3, 5, 9], 17⟩,
  ⟨17902633501463, 3, [0, 5, 7, 9], 17⟩, ⟨17902733378327, 3, [0, 5, 6, 9], 21⟩, ⟨22299639300887, 3, [3, 5, 7], 19⟩, ⟨22300679226135, 3, [5, 7, 8, 9], 29⟩, ⟨26698792846103, 3, [0, 6, 8, 9], 22⟩
]

private theorem localIndexSound268 : checkSeedIndex localPlan268 localIndex268 = true :=
  index_of_summary_map localPlan268 (by decide +kernel)

private def localTags268 : Array Nat :=
  #[
  3831295851486814617343983044943342565509482891107762189, 3927078284405467205489004315868823639275195541739929641, 3927078284404074089437291143613001449588866952943304746, 4022860717232131920597971264328581691000084763933081642,
  3927078284404074068174835190992978606546617487495987243, 4022860717232131920597971264328581506532362551860854826, 3735507572652208844932724646682590302654521534227349547, 3831295942787461660020497944265536956955425135965831208,
  4501768496800599000376152045404253073734765599451316265, 396922410408050725797933543802609807301611943611269582853, 4118643150060188369397556847851211903877071102537895976, 2969248201172295486800296321653338727131226808053137455,
  396539299676973412128451297683816778930956622201566068768, 398359056196093103470887016693219719607501555393682739240, 4022860717232131899340382847367515441391575569755803692, 3927078284404074089281521841708890310027560369884430379,
  3065036480073796710448551240212119139778721096173027370, 3735507572652208823695905100241804546695966999380295713, 394527846664971861554971592260101294365460048208611311656, 3735507572652208823695905100241729136403378869128597523,
  3831295942787461659999728756893052863241649238558965800, 393665804769028738291436897337242357784416637086662787113, 4501768496800599000376152045404177440928872420400041997, 1825838010634646978431572645382749275268181722748162104,
  4118643150060188369397556847851211903877053527262560280, 4022860717232131899340706816275796757461887641688932399, 3256601254609069192938888703684611032904995318319218731, 394815198348027844853191051423202335694095607611641036839,
  395485672454865572075934792726154088650234245925764005922, 4022860717232131899340382847367440085295868210746298394, 3927078284404074089281521683250147374519142443090116651, 3160818912812649859392889511494635397168434930046926890,
  395485672454865571735652425805215625186859638493995794466, 395964590465235390423413879998457086334387365373418803202, 3256601254607680139049144342970455303078648750847168545, 392324865325121336910547358950124190166666909726185881639,
  396826626514412355438436229400289243497337060397085032474, 1397901278014343015794375959521947339853862
]

private theorem localCoverage268 :
    indexedCliqueCoverage localPlan268 localIndex268 17902632715031 34977393435415 localTags268 = true := by decide +kernel

theorem localCovered268 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902632715031 x) (upper : packedSubset x 34977393435415)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan268 localIndex268 localIndexSound268
    localCoverage268 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows268 kept (equal rfl ▸ correct) noClique

private def localKeys269 : List Nat := [17902632715063, 17902633239351, 17902666269495, 17902666793783, 17902699823927, 26698725737271]

private def localRows269 : List LiftReceipt := [liftRows126[6]'(by decide), liftRows126[10]'(by decide), liftRows126[9]'(by decide), liftRows126[11]'(by decide), liftRows126[8]'(by decide), liftRows126[7]'(by decide)]

private theorem alignedRows269 :
    localRows269.map (fun row => row.record.core) = localKeys269 := by rfl

private def localPlan269 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[54]'(by decide), batch1[0]'(by decide), batch1[24]'(by decide), batch7[26]'(by decide), batch9[24]'(by decide), batch13[61]'(by decide),
  batch15[20]'(by decide), batch18[2]'(by decide), batch18[38]'(by decide), batch18[48]'(by decide), batch20[36]'(by decide), batch21[12]'(by decide),
  batch21[62]'(by decide), batch28[43]'(by decide), batch29[6]'(by decide), batch29[14]'(by decide), batch29[18]'(by decide), batch29[19]'(by decide),
  batch29[61]'(by decide), batch31[28]'(by decide), batch31[63]'(by decide), batch34[24]'(by decide), batch34[27]'(by decide), batch34[47]'(by decide),
  batch37[20]'(by decide), batch37[63]'(by decide), batch39[60]'(by decide), batch39[61]'(by decide), batch52[17]'(by decide), batch53[48]'(by decide),
  batch55[13]'(by decide), batch59[18]'(by decide), batch61[18]'(by decide), batch62[34]'(by decide), batch63[14]'(by decide), batch81[24]'(by decide),
  batch81[52]'(by decide), batch82[15]'(by decide), batch86[15]'(by decide)
]
  ears := #[]
  accepted := localKeys269.contains
  exactCore := true

private def localIndex269 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17910149431831, 3, [5, 6, 7, 9], 25⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨22299672592919, 2, [0, 2, 6, 7, 8], 14⟩, ⟨17901576274711, 3, [0, 5, 8, 9], 30⟩, ⟨17901626606135, 2, [0, 3, 4, 5, 6], 23⟩, ⟨17902632723223, 2, [0, 1, 3, 4, 9], 28⟩,
  ⟨17903706456887, 3, [0, 3, 4, 9], 29⟩, ⟨17905854464791, 3, [0, 3, 5, 9], 27⟩, ⟨17905887494935, 3, [0, 3, 5, 9], 27⟩, ⟨17905921049143, 3, [0, 6, 9], 24⟩, ⟨17910216016663, 3, [0, 6, 9], 24⟩, ⟨17914443875095, 3, [0, 3, 7, 9], 27⟩,
  ⟨17918805951255, 3, [0, 7, 9], 24⟩, ⟨18451348865559, 3, [0, 5, 8], 26⟩, ⟨18452388528919, 3, [0, 7, 9], 19⟩, ⟨18452389052951, 2, [0, 1, 7, 8, 9], 18⟩, ⟨18452422083095, 2, [0, 1, 7, 8, 9], 18⟩, ⟨18452455637527, 2, [1, 6, 7, 8, 9], 18⟩,
  ⟨18468494656279, 3, [0, 7, 9], 21⟩, ⟨19001137709623, 3, [0, 6, 8], 26⟩, ⟨19002144342583, 2, [0, 3, 7, 8, 9], 17⟩, ⟨20100615782935, 3, [0, 2, 8, 9], 18⟩, ⟨20100649337399, 3, [0, 4, 6], 24⟩, ⟨20101655970359, 3, [4, 7, 8, 9], 25⟩,
  ⟨22299639562775, 3, [0, 2, 5, 7], 25⟩, ⟨22316785353495, 3, [0, 3, 7, 9], 19⟩, ⟨26698726261271, 2, [5, 6, 7, 8, 9], 14⟩, ⟨26698759291415, 3, [5, 6, 8, 9], 17⟩, ⟨17902632977207, 3, [0, 1, 5, 9], 32⟩, ⟨17902649492279, 3, [0, 4, 8, 9], 28⟩,
  ⟨17902733378327, 3, [0, 5, 6, 9], 21⟩, ⟨17906927682359, 3, [0, 3, 7, 9], 21⟩, ⟨17911222649655, 3, [0, 1, 3, 9], 24⟩, ⟨17918739366711, 3, [0, 3, 4, 5], 17⟩, ⟨17919812584247, 3, [0, 1, 3, 9], 17⟩, ⟨22299606008631, 3, [0, 3, 5, 7], 21⟩,
  ⟨22299639038775, 3, [0, 3, 8, 9], 19⟩, ⟨22300679226135, 3, [5, 7, 8, 9], 29⟩, ⟨26697719104311, 2, [0, 1, 3, 8, 9], 15⟩
]

private theorem localIndexSound269 : checkSeedIndex localPlan269 localIndex269 = true :=
  index_of_summary_map localPlan269 (by decide +kernel)

private def localTags269 : Array Nat :=
  #[
  3831295851486814617343983044943342565509482891107762189, 3927078284405461080302551979597941469929169954582167593, 3160818821781009320006122441046097782022884497561161762, 393953149144911034543404697869538942946312377344215941154,
  3927078284404074068174510350563953651092080795461488652, 392899542384270732424940265211747582794017392991656411178, 2394559450634217086372395889985569278606998118070222879, 394809232407110518022615423257660619680043793807268839450,
  394240497904896850791060647949888814729617473035369386019, 3831295851486814617343983044943417737139455753470349327, 392995311662870432813619039430462023126923842807990452265, 75651258266692165570566
]

private theorem localCoverage269 :
    indexedCliqueCoverage localPlan269 localIndex269 17902632715063 34977393435447 localTags269 = true := by decide +kernel

theorem localCovered269 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902632715063 x) (upper : packedSubset x 34977393435447)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan269 localIndex269 localIndexSound269
    localCoverage269 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows269 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8

namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys270 : List Nat := [17902632715039, 26698725737247]

private def localRows270 : List LiftReceipt := [liftRows126[12]'(by decide), liftRows126[13]'(by decide)]

private theorem alignedRows270 :
    localRows270.map (fun row => row.record.core) = localKeys270 := by rfl

private def localPlan270 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch9[63]'(by decide), batch13[61]'(by decide), batch14[19]'(by decide), batch15[19]'(by decide), batch18[35]'(by decide), batch19[16]'(by decide),
  batch20[57]'(by decide), batch29[6]'(by decide), batch32[2]'(by decide), batch34[46]'(by decide), batch52[16]'(by decide), batch53[47]'(by decide),
  batch54[23]'(by decide), batch54[53]'(by decide), batch56[61]'(by decide), batch59[17]'(by decide), batch63[13]'(by decide), batch82[15]'(by decide)
]
  ears := #[]
  accepted := localKeys270.contains
  exactCore := true

private def localIndex270 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901659636255, 2, [0, 1, 3, 4, 6], 23⟩, ⟨17902632723223, 2, [0, 1, 3, 4, 9], 28⟩, ⟨17902633239071, 2, [0, 1, 3, 4, 5], 26⟩, ⟨17903706456863, 3, [1, 7, 9], 17⟩, ⟨17905887494687, 3, [1, 5, 9], 26⟩, ⟨17908001424151, 3, [0, 3, 7, 9], 33⟩,
  ⟨17911222649375, 3, [0, 1, 2, 9], 22⟩, ⟨18452388528919, 3, [0, 7, 9], 19⟩, ⟨19002144342807, 3, [0, 3, 5, 9], 25⟩, ⟨20101655970335, 3, [0, 1, 9], 24⟩, ⟨17902632977183, 3, [0, 1, 9], 33⟩, ⟨17902649492255, 2, [0, 1, 3, 4, 9], 26⟩,
  ⟨17902666269471, 3, [0, 1, 5, 9], 21⟩, ⟨17902699823903, 2, [0, 1, 4, 5, 6], 24⟩, ⟨17903740011295, 2, [0, 1, 6, 7, 9], 23⟩, ⟨17906927682335, 3, [1, 3, 7, 9], 22⟩, ⟨17919812584223, 3, [0, 1, 9], 24⟩, ⟨22300679226135, 3, [5, 7, 8, 9], 29⟩
]

private theorem localIndexSound270 : checkSeedIndex localPlan270 localIndex270 = true :=
  index_of_summary_map localPlan270 (by decide +kernel)

private def localTags270 : Array Nat :=
  #[
  3160818821779622307883271846162057882137265992555626500, 392995323355061938762432319189441986922707993457016111138, 393091105787732504045957001570205352386015673640565477392, 393468278347584630698543579703862429967234688329171009576,
  21459062281564329924326771470993937666054
]

private theorem localCoverage270 :
    indexedCliqueCoverage localPlan270 localIndex270 17902632715023 34977393435455 localTags270 = true := by decide +kernel

theorem localCovered270 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902632715023 x) (upper : packedSubset x 34977393435455)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan270 localIndex270 localIndexSound270
    localCoverage270 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows270 kept (equal rfl ▸ correct) noClique

private def localKeys271 : List Nat := [17902632714903, 17902632723095, 17902633239191, 17902666269335, 17902666793623, 17902699823767, 17902699831959, 17902733378199, 17906927682199, 17906928206487, 17906961236631, 17906994791063, 17911222649495, 17911256203927, 17911289758359, 17915517616791, 17915551171223, 17919812584087, 17919813108375, 17924107551383, 17924108075671, 17928402518679, 26698725737111, 26698792845975]

private def localRows271 : List LiftReceipt := [liftRows126[14]'(by decide), liftRows127[4]'(by decide), liftRows126[31]'(by decide), liftRows126[26]'(by decide), liftRows127[3]'(by decide), liftRows126[22]'(by decide), liftRows127[5]'(by decide), liftRows126[30]'(by decide), liftRows126[19]'(by decide), liftRows127[1]'(by decide), liftRows126[28]'(by decide), liftRows126[25]'(by decide), liftRows126[17]'(by decide), liftRows126[27]'(by decide), liftRows126[24]'(by decide), liftRows126[21]'(by decide), liftRows126[29]'(by decide), liftRows126[16]'(by decide), liftRows127[0]'(by decide), liftRows126[20]'(by decide), liftRows127[2]'(by decide), liftRows126[18]'(by decide), liftRows126[15]'(by decide), liftRows126[23]'(by decide)]

private theorem alignedRows271 :
    localRows271.map (fun row => row.record.core) = localKeys271 := by rfl

private def localPlan271 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[30]'(by decide), batch0[51]'(by decide), batch0[54]'(by decide), batch1[0]'(by decide), batch1[24]'(by decide), batch1[26]'(by decide),
  batch1[32]'(by decide), batch1[33]'(by decide), batch1[46]'(by decide), batch2[58]'(by decide), batch3[6]'(by decide), batch3[33]'(by decide),
  batch6[48]'(by decide), batch6[60]'(by decide), batch7[25]'(by decide), batch8[60]'(by decide), batch13[50]'(by decide), batch14[15]'(by decide),
  batch14[45]'(by decide), batch14[61]'(by decide), batch15[17]'(by decide), batch16[53]'(by decide), batch16[62]'(by decide), batch17[30]'(by decide),
  batch19[28]'(by decide), batch19[40]'(by decide), batch21[23]'(by decide), batch21[32]'(by decide), batch21[61]'(by decide), batch27[28]'(by decide),
  batch28[2]'(by decide), batch28[36]'(by decide), batch28[47]'(by decide), batch29[5]'(by decide), batch32[1]'(by decide), batch33[56]'(by decide),
  batch34[24]'(by decide), batch34[49]'(by decide), batch37[20]'(by decide), batch37[55]'(by decide), batch39[60]'(by decide), batch39[61]'(by decide),
  batch39[63]'(by decide), batch54[21]'(by decide), batch58[42]'(by decide), batch58[58]'(by decide), batch58[61]'(by decide), batch59[15]'(by decide),
  batch60[51]'(by decide), batch62[0]'(by decide), batch64[34]'(by decide), batch82[19]'(by decide), batch82[23]'(by decide), batch86[34]'(by decide),
  batch93[57]'(by decide), batch98[0]'(by decide)
]
  ears := #[]
  accepted := localKeys271.contains
  exactCore := true

private def localIndex271 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901592535575, 2, [0, 1, 3, 4, 6], 23⟩, ⟨17905853948439, 3, [0, 1, 4, 7], 22⟩, ⟨17910149431831, 3, [5, 6, 7, 9], 25⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨22299672592919, 2, [0, 2, 6, 7, 8], 14⟩, ⟨22300679225879, 3, [5, 7, 8, 9], 15⟩,
  ⟨26701946962455, 3, [0, 5, 8], 15⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17901558981303, 2, [0, 3, 4, 5, 6], 28⟩, ⟨17901559235255, 2, [0, 1, 3, 5, 9], 27⟩, ⟨17901559243415, 2, [3, 4, 5, 6, 7], 27⟩, ⟨17901559505559, 2, [3, 4, 5, 6, 7], 26⟩,
  ⟨17901575750327, 2, [0, 3, 4, 5, 8], 25⟩, ⟨17901575758471, 2, [0, 1, 3, 4, 6], 25⟩, ⟨17901576274583, 2, [0, 1, 3, 5, 6], 25⟩, ⟨17901626081975, 2, [0, 3, 4, 5, 6], 23⟩, ⟨17902632714935, 3, [0, 1, 3, 9], 19⟩, ⟨17902632977047, 3, [0, 1, 3, 5], 29⟩,
  ⟨17902649492119, 2, [3, 4, 5, 8, 9], 25⟩, ⟨17902700347927, 2, [5, 6, 7, 8, 9], 23⟩, ⟨17903706456759, 2, [0, 3, 4, 5, 9], 22⟩, ⟨17903740011159, 3, [3, 5, 6, 9], 27⟩, ⟨17903773565591, 2, [3, 4, 5, 6, 9], 22⟩, ⟨17904780198551, 3, [0, 3, 7, 9], 33⟩,
  ⟨17910148907703, 3, [0, 1, 3, 9], 29⟩, ⟨17910148915863, 3, [3, 4, 6, 7], 17⟩, ⟨17918738842295, 3, [0, 1, 3, 9], 25⟩, ⟨17918738850455, 2, [3, 4, 5, 6, 7], 19⟩, ⟨17918805951127, 2, [3, 4, 5, 6, 7], 19⟩, ⟨18451314786999, 3, [1, 3, 8], 23⟩,
  ⟨18451315311255, 2, [0, 2, 3, 4, 5], 18⟩, ⟨18451348341399, 2, [0, 2, 3, 5, 6], 18⟩, ⟨18451381895831, 2, [2, 3, 4, 5, 6], 18⟩, ⟨18452388528791, 3, [2, 9], 25⟩, ⟨19002144342679, 3, [0, 3, 5, 9], 33⟩, ⟨20100582752791, 3, [0, 5, 7], 17⟩,
  ⟨20100615782935, 3, [0, 2, 8, 9], 18⟩, ⟨20101655970455, 2, [3, 4, 7, 8, 9], 16⟩, ⟨22299639562775, 3, [0, 2, 5, 7], 25⟩, ⟨22303934005783, 3, [0, 2, 5, 9], 29⟩, ⟨26698726261271, 2, [5, 6, 7, 8, 9], 14⟩, ⟨26698759291415, 3, [5, 6, 8, 9], 17⟩,
  ⟨26714831864471, 2, [0, 2, 7, 8, 9], 14⟩, ⟨17902666269367, 3, [0, 3, 5, 9], 23⟩, ⟨17905854464695, 3, [0, 3, 5, 9], 35⟩, ⟨17905888019095, 3, [3, 5, 6, 7], 17⟩, ⟨17905954603671, 3, [5, 6, 8, 9], 25⟩, ⟨17906927682231, 3, [0, 3, 7, 9], 23⟩,
  ⟨17910249570967, 3, [3, 4, 6, 7], 21⟩, ⟨17915584725527, 3, [6, 7, 8, 9], 26⟩, ⟨17931623744151, 3, [3, 4, 5, 7], 17⟩, ⟨22300679234071, 2, [4, 5, 7, 8, 9], 16⟩, ⟨22300679226007, 3, [5, 7, 8, 9], 25⟩, ⟨26698725745303, 3, [7, 8, 9], 19⟩,
  ⟨17906927690263, 2, [0, 1, 3, 4, 7], 23⟩, ⟨26701946962455, 3, [0, 2, 5, 8], 22⟩
]

private theorem localIndexSound271 : checkSeedIndex localPlan271 localIndex271 = true :=
  index_of_summary_map localPlan271 (by decide +kernel)

private def localTags271 : Array Nat :=
  #[
  3160818821779622307883271846162057882137265992555692036, 395485666608635995542910960801068328520585820525759496226, 3262587656704037200652683475976472476785394222138654759, 3741492513224627468889664148975256097414434423782768679,
  3256601345975228056176206141251746399500025062851412008, 3741492513224627468889664069747093583150096830238818343, 3735507663997455655316107790963363139350412715581046824, 3831295942809760363478095498542108641055170169265520680,
  3256601254607680160301540542296313277803336499894812713, 395006758829045239287352669715966907241468003662286028839, 395389885637331877170041153249150231594554735010171519010, 395868746649203381739250285595750316965879967412578750492,
  3831295851486814617343983044943418069192952594437247010, 3735507663328432278497510175687861195312680257421180969, 3166762840283895963391972091443070218107947670093496360, 395294104666005470281254606262848206909787212440609947682,
  395581451964489627760228906872565860355381571718909923331, 4118643150060188369397556847851211903877071098240765983, 394336312490248016165301776566756187230778560359655079983, 4022860717232131899340382847367440085295850725666459666,
  4118643150060188369397881054445264970870430304765411371, 3927078284404074068174832497223363586657047028548763695, 4022860717232131920587586195231656414875570410864967722, 2969248201239198402846391660527058351519973173829238827,
  395773015368620421758324148484714699221436739096559026208, 395964587450440866297445219493555750860499591682236223522, 2298771080232755590982329564629264119747482887055872037, 4501768496800599000376152045404177440928872420400037913,
  395868777249081700540253368498526228864542505066107703349, 3927078284404074068174510350564029153614167191083618338, 3831295851488206393492662377020841216435054510363836458, 393569997491163470736285953201167937036895308787168706601,
  3256601254607680139049144342970379946981235082937372683, 393474238442339307391432028451567245851083630474694365200, 392516444806016835014094569546830274348868816561025646616, 393186891143810529706629465127850470601862730821403938860,
  4104
]

private theorem localCoverage271 :
    indexedCliqueCoverage localPlan271 localIndex271 17902632714887 34977393435319 localTags271 = true := by decide +kernel

theorem localCovered271 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902632714887 x) (upper : packedSubset x 34977393435319)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan271 localIndex271 localIndexSound271
    localCoverage271 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows271 kept (equal rfl ▸ correct) noClique

private def localKeys272 : List Nat := []

private def localRows272 : List LiftReceipt := []

private theorem alignedRows272 :
    localRows272.map (fun row => row.record.core) = localKeys272 := by rfl

private def localPlan272 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[9]'(by decide), batch0[12]'(by decide), batch0[26]'(by decide), batch0[32]'(by decide), batch0[46]'(by decide), batch0[57]'(by decide),
  batch1[7]'(by decide), batch1[45]'(by decide), batch13[48]'(by decide), batch13[49]'(by decide), batch13[60]'(by decide), batch14[52]'(by decide),
  batch16[2]'(by decide), batch17[29]'(by decide), batch18[1]'(by decide), batch19[9]'(by decide), batch19[27]'(by decide), batch20[3]'(by decide),
  batch20[58]'(by decide), batch32[0]'(by decide), batch34[48]'(by decide), batch54[20]'(by decide), batch92[39]'(by decide)
]
  ears := #[]
  accepted := localKeys272.contains
  exactCore := true

private def localIndex272 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901559235215, 3, [1, 3, 5, 9], 44⟩, ⟨17901559497359, 3, [0, 1, 3, 5], 19⟩, ⟨17901575750287, 3, [3, 5, 8], 26⟩, ⟨17901626081935, 2, [0, 1, 3, 5, 6], 22⟩, ⟨17902632714895, 3, [0, 1, 3, 5], 15⟩, ⟨17918738842255, 3, [1, 2, 3, 9], 25⟩,
  ⟨18451314786959, 3, [2, 3, 8], 28⟩, ⟨17901558981295, 2, [1, 3, 4, 5, 6], 28⟩, ⟨17902632714911, 2, [0, 1, 2, 3, 9], 29⟩, ⟨17902632714927, 3, [0, 1, 3, 9], 19⟩, ⟨17902632723087, 2, [1, 3, 4, 9], 28⟩, ⟨17902666269327, 3, [1, 3, 5, 9], 23⟩,
  ⟨17903706981007, 2, [1, 3, 5, 7, 9], 22⟩, ⟨17904780198543, 2, [1, 2, 3, 7, 9], 22⟩, ⟨17905854464655, 3, [1, 3, 5, 9], 41⟩, ⟨17906927682191, 3, [1, 3, 5, 9], 33⟩, ⟨17910148907695, 3, [0, 1, 3, 9], 35⟩, ⟨17910149431823, 3, [5, 6, 7, 9], 25⟩,
  ⟨17911222649487, 3, [1, 3, 7, 9], 33⟩, ⟨19002144342671, 2, [1, 2, 3, 5, 9], 17⟩, ⟨20101655970447, 2, [1, 3, 8, 9], 16⟩, ⟨17902666269359, 2, [0, 1, 3, 5, 9], 25⟩, ⟨17902649492111, 2, [3, 5, 8, 9], 27⟩
]

private theorem localIndexSound272 : checkSeedIndex localPlan272 localIndex272 = true :=
  index_of_summary_map localPlan272 (by decide +kernel)

private def localTags272 : Array Nat :=
  #[
  3256601254607680139049144342970379946981235082668605444, 392612206777487458034880766850488258619829111723194318887, 392414689124763270524831669861238895831703836898771009562, 392324847786789482249960738777393521774924197982266003461,
  393180936895196214954010843374814050422365052501830209546, 3065036388862362857053067400263990363519305810548101125, 394432056924011188717374812035370216477691380878069071905, 1163300049969866018816
]

private theorem localCoverage272 :
    indexedCliqueCoverage localPlan272 localIndex272 17902632714895 34977393435327 localTags272 = true := by decide +kernel

theorem localCovered272 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902632714895 x) (upper : packedSubset x 34977393435327)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan272 localIndex272 localIndexSound272
    localCoverage272 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows272 kept (equal rfl ▸ correct) noClique

private def localKeys273 : List Nat := [17902632715159, 17902633239447, 17919812584343, 17919813108631]

private def localRows273 : List LiftReceipt := [liftRows127[6]'(by decide), liftRows127[8]'(by decide), liftRows127[7]'(by decide), liftRows127[9]'(by decide)]

private theorem alignedRows273 :
    localRows273.map (fun row => row.record.core) = localKeys273 := by rfl

private def localPlan273 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[9]'(by decide), batch0[12]'(by decide), batch0[26]'(by decide), batch0[32]'(by decide), batch0[46]'(by decide), batch0[54]'(by decide),
  batch0[57]'(by decide), batch1[7]'(by decide), batch1[45]'(by decide), batch1[49]'(by decide), batch1[50]'(by decide), batch2[60]'(by decide),
  batch6[50]'(by decide), batch13[48]'(by decide), batch13[49]'(by decide), batch14[52]'(by decide), batch14[61]'(by decide), batch15[21]'(by decide),
  batch15[22]'(by decide), batch18[1]'(by decide), batch18[2]'(by decide), batch18[49]'(by decide), batch19[9]'(by decide), batch19[27]'(by decide),
  batch20[3]'(by decide), batch20[58]'(by decide), batch27[30]'(by decide), batch32[0]'(by decide), batch32[1]'(by decide), batch34[48]'(by decide),
  batch34[49]'(by decide), batch37[63]'(by decide), batch38[56]'(by decide), batch54[20]'(by decide), batch54[24]'(by decide), batch54[54]'(by decide),
  batch59[19]'(by decide), batch61[19]'(by decide), batch81[25]'(by decide), batch82[15]'(by decide), batch82[16]'(by decide), batch90[7]'(by decide),
  batch92[39]'(by decide), batch93[12]'(by decide)
]
  ears := #[]
  accepted := localKeys273.contains
  exactCore := true

private def localIndex273 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901559235215, 3, [1, 3, 5, 9], 44⟩, ⟨17901559497359, 3, [0, 1, 3, 5], 19⟩, ⟨17901575750287, 3, [3, 5, 8], 26⟩, ⟨17901626081935, 2, [0, 1, 3, 5, 6], 22⟩, ⟨17902632714895, 3, [0, 1, 3, 5], 15⟩, ⟨17910149431831, 3, [5, 6, 7, 9], 25⟩,
  ⟨17918738842255, 3, [1, 2, 3, 9], 25⟩, ⟨18451314786959, 3, [2, 3, 8], 28⟩, ⟨17901558981295, 2, [1, 3, 4, 5, 6], 28⟩, ⟨17901558981519, 2, [0, 3, 4, 5, 6], 28⟩, ⟨17901558981527, 2, [0, 3, 4, 5, 6], 28⟩, ⟨17901559235479, 3, [0, 3, 5, 9], 35⟩,
  ⟨17901575750551, 3, [0, 3, 8, 9], 35⟩, ⟨17902632714911, 2, [0, 1, 2, 3, 9], 29⟩, ⟨17902632714927, 3, [0, 1, 3, 9], 19⟩, ⟨17902666269327, 3, [1, 3, 5, 9], 23⟩, ⟨17902700347927, 2, [5, 6, 7, 8, 9], 23⟩, ⟨17903706456975, 2, [0, 1, 3, 7, 9], 22⟩,
  ⟨17903706456983, 3, [0, 3, 7, 9], 35⟩, ⟨17905854464655, 3, [1, 3, 5, 9], 41⟩, ⟨17905854464791, 3, [0, 3, 5, 9], 27⟩, ⟨17905921049367, 3, [0, 6, 9], 24⟩, ⟨17906927682191, 3, [1, 3, 5, 9], 33⟩, ⟨17910148907695, 3, [0, 1, 3, 9], 35⟩,
  ⟨17910149431823, 3, [5, 6, 7, 9], 25⟩, ⟨17911222649487, 3, [1, 3, 7, 9], 33⟩, ⟨18451314787223, 3, [1, 3, 8], 21⟩, ⟨19002144342671, 2, [1, 2, 3, 5, 9], 17⟩, ⟨19002144342679, 3, [0, 3, 5, 9], 33⟩, ⟨20101655970447, 2, [1, 3, 8, 9], 16⟩,
  ⟨20101655970455, 2, [3, 4, 7, 8, 9], 16⟩, ⟨22316785353495, 3, [0, 3, 7, 9], 19⟩, ⟨26697651995543, 3, [0, 3, 8, 9], 17⟩, ⟨17902666269359, 2, [0, 1, 3, 5, 9], 25⟩, ⟨17902666269591, 3, [0, 3, 5, 9], 23⟩, ⟨17902699824023, 3, [0, 3, 6, 9], 22⟩,
  ⟨17906927682455, 3, [0, 3, 5, 9], 27⟩, ⟨17911222649751, 3, [0, 3, 7, 9], 27⟩, ⟨22299606008727, 3, [0, 3, 5, 7], 27⟩, ⟨22300679226135, 3, [5, 7, 8, 9], 29⟩, ⟨22300679226127, 3, [5, 7, 8, 9], 29⟩, ⟨17901576274703, 3, [1, 5, 8, 9], 30⟩,
  ⟨17902649492111, 2, [3, 5, 8, 9], 27⟩, ⟨17902733378455, 2, [0, 3, 5, 6, 9], 25⟩
]

private theorem localIndexSound273 : checkSeedIndex localPlan273 localIndex273 = true :=
  index_of_summary_map localPlan273 (by decide +kernel)

private def localTags273 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 395006755906153466629083272335052251981908592750768554017, 394815191040341248834103263816671003526918714439187763226, 394048951947595181304299585299521449642216289617836249125,
  3927078284404074068174510350563953649944489787650740267, 4022860717232131920566816532420079279781451628314034218, 2496315040386440437903133658467840097438394496632946731, 478910704267994938057710911359893656010247489655406623,
  3831295851486814617343983044943342565509482891107762189, 392612212623650114956863914849883952670972613218934587433, 3160818821779622307883271851093341582661968244510752794, 3065036388863749188647206504995439900022308613065736226,
  2394559359065967566777465630659774564872259842449018895, 393953153529438248642280811488893710615597048642907602970, 3831295851486814617343983044943342565509500582347476995, 393091092635066587480766729942119503610730146201264132097,
  335276736517
]

private theorem localCoverage273 :
    indexedCliqueCoverage localPlan273 localIndex273 17902632715143 34977393435583 localTags273 = true := by decide +kernel

theorem localCovered273 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902632715143 x) (upper : packedSubset x 34977393435583)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan273 localIndex273 localIndexSound273
    localCoverage273 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows273 kept (equal rfl ▸ correct) noClique

private def localKeys274 : List Nat := []

private def localRows274 : List LiftReceipt := []

private theorem alignedRows274 :
    localRows274.map (fun row => row.record.core) = localKeys274 := by rfl

private def localPlan274 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[54]'(by decide), batch1[46]'(by decide), batch1[47]'(by decide), batch2[58]'(by decide), batch2[59]'(by decide), batch3[21]'(by decide),
  batch6[48]'(by decide), batch6[49]'(by decide), batch7[25]'(by decide), batch8[60]'(by decide), batch8[61]'(by decide), batch13[50]'(by decide),
  batch13[51]'(by decide), batch15[17]'(by decide), batch15[18]'(by decide), batch19[28]'(by decide), batch19[29]'(by decide), batch21[23]'(by decide),
  batch21[24]'(by decide), batch27[28]'(by decide), batch27[29]'(by decide), batch31[63]'(by decide), batch32[1]'(by decide), batch33[27]'(by decide),
  batch36[38]'(by decide), batch54[22]'(by decide), batch58[42]'(by decide), batch58[43]'(by decide), batch59[15]'(by decide), batch59[16]'(by decide),
  batch92[49]'(by decide)
]
  ears := #[]
  accepted := localKeys274.contains
  exactCore := true

private def localIndex274 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17910149431831, 3, [5, 6, 7, 9], 25⟩, ⟨17901558981303, 2, [0, 3, 4, 5, 6], 28⟩, ⟨17901558981335, 3, [1, 4, 9], 33⟩, ⟨17901559235255, 2, [0, 1, 3, 5, 9], 27⟩, ⟨17901559235159, 3, [0, 3, 5, 9], 44⟩, ⟨17901559497303, 3, [0, 1, 3, 5], 19⟩,
  ⟨17901575750327, 2, [0, 3, 4, 5, 8], 25⟩, ⟨17901575750231, 3, [3, 5, 8], 26⟩, ⟨17901576274583, 2, [0, 1, 3, 5, 6], 25⟩, ⟨17901626081975, 2, [0, 3, 4, 5, 6], 23⟩, ⟨17901626081879, 2, [0, 1, 3, 5, 6], 23⟩, ⟨17902632714935, 3, [0, 1, 3, 9], 19⟩,
  ⟨17902632714839, 3, [0, 1, 3, 5], 15⟩, ⟨17903706456759, 2, [0, 3, 4, 5, 9], 22⟩, ⟨17903706456791, 2, [0, 2, 3, 7, 9], 22⟩, ⟨17910148907703, 3, [0, 1, 3, 9], 29⟩, ⟨17910148907735, 3, [0, 2, 3, 9], 29⟩, ⟨17918738842295, 3, [0, 1, 3, 9], 25⟩,
  ⟨17918738842199, 3, [0, 2, 3, 9], 25⟩, ⟨18451314786999, 3, [1, 3, 8], 23⟩, ⟨18451314786903, 3, [2, 3, 8], 28⟩, ⟨19002144342583, 2, [0, 3, 7, 8, 9], 17⟩, ⟨19002144342679, 3, [0, 3, 5, 9], 33⟩, ⟨20100582228695, 3, [2, 3, 6], 17⟩,
  ⟨22299605484247, 3, [0, 2, 3, 9], 25⟩, ⟨17902666269271, 3, [0, 3, 5, 9], 23⟩, ⟨17905854464695, 3, [0, 3, 5, 9], 35⟩, ⟨17905854464599, 3, [0, 3, 5, 9], 41⟩, ⟨17906927682231, 3, [0, 3, 7, 9], 23⟩, ⟨17906927682135, 3, [0, 3, 5, 9], 33⟩,
  ⟨17902666269303, 2, [0, 1, 3, 5, 9], 26⟩
]

private theorem localIndexSound274 : checkSeedIndex localPlan274 localIndex274 = true :=
  index_of_summary_map localPlan274 (by decide +kernel)

private def localTags274 : Array Nat :=
  #[
  2394559359065967566777140790297240270102682377401466887, 394527842280019541861286059868736284907169928356917346330, 393282675038339539799238020536597570835871265994040414230, 394048931577336296032164241850590998074795051322292310023,
  393091107249480838627855290824334802545188630762977169408, 3256601254607680139049144342970379946981235082936848388, 2394559450121308113588190194829033971324795287230939175, 392324869709670857199191151023294649893004491359887753242,
  103768288821696724594429640580434211538577329557530
]

private theorem localCoverage274 :
    indexedCliqueCoverage localPlan274 localIndex274 17902632714823 34977393435647 localTags274 = true := by decide +kernel

theorem localCovered274 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902632714823 x) (upper : packedSubset x 34977393435647)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan274 localIndex274 localIndexSound274
    localCoverage274 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows274 kept (equal rfl ▸ correct) noClique

private def localKeys275 : List Nat := [17902632718871, 17902632718879, 17902632718903, 17902632727063, 17902649496087, 17902699827735, 17904780202519, 17906927686167, 17906927686199, 17911222653463, 17911222653495, 17911256207927, 17919812588055, 17919812588087, 17921960071703, 26698725741079, 26698742518303]

private def localRows275 : List LiftReceipt := [liftRows127[10]'(by decide), liftRows127[25]'(by decide), liftRows127[20]'(by decide), liftRows127[19]'(by decide), liftRows127[18]'(by decide), liftRows127[17]'(by decide), liftRows127[15]'(by decide), liftRows127[14]'(by decide), liftRows127[23]'(by decide), liftRows127[13]'(by decide), liftRows127[22]'(by decide), liftRows127[24]'(by decide), liftRows127[12]'(by decide), liftRows127[21]'(by decide), liftRows127[16]'(by decide), liftRows127[11]'(by decide), liftRows127[26]'(by decide)]

private theorem alignedRows275 :
    localRows275.map (fun row => row.record.core) = localKeys275 := by rfl

private def localPlan275 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[30]'(by decide), batch0[34]'(by decide), batch0[51]'(by decide), batch1[0]'(by decide), batch1[24]'(by decide), batch1[26]'(by decide),
  batch1[31]'(by decide), batch1[32]'(by decide), batch1[33]'(by decide), batch3[9]'(by decide), batch3[28]'(by decide), batch3[54]'(by decide),
  batch8[54]'(by decide), batch10[2]'(by decide), batch14[17]'(by decide), batch14[19]'(by decide), batch14[21]'(by decide), batch14[54]'(by decide),
  batch17[40]'(by decide), batch17[56]'(by decide), batch17[60]'(by decide), batch18[23]'(by decide), batch18[27]'(by decide), batch18[40]'(by decide),
  batch18[48]'(by decide), batch18[51]'(by decide), batch19[18]'(by decide), batch20[19]'(by decide), batch20[20]'(by decide), batch20[24]'(by decide),
  batch20[57]'(by decide), batch21[14]'(by decide), batch21[45]'(by decide), batch21[49]'(by decide), batch21[50]'(by decide), batch21[54]'(by decide),
  batch22[21]'(by decide), batch22[23]'(by decide), batch27[34]'(by decide), batch27[63]'(by decide), batch28[29]'(by decide), batch28[39]'(by decide),
  batch28[50]'(by decide), batch29[8]'(by decide), batch31[9]'(by decide), batch31[10]'(by decide), batch31[14]'(by decide), batch31[31]'(by decide),
  batch31[63]'(by decide), batch32[4]'(by decide), batch33[52]'(by decide), batch34[24]'(by decide), batch34[46]'(by decide), batch34[47]'(by decide),
  batch34[53]'(by decide), batch34[54]'(by decide), batch34[60]'(by decide), batch34[61]'(by decide), batch35[5]'(by decide), batch35[19]'(by decide),
  batch35[43]'(by decide), batch35[53]'(by decide), batch36[43]'(by decide), batch36[48]'(by decide), batch37[6]'(by decide), batch37[10]'(by decide),
  batch37[48]'(by decide), batch38[2]'(by decide), batch38[60]'(by decide), batch38[61]'(by decide), batch39[28]'(by decide), batch40[7]'(by decide),
  batch48[12]'(by decide), batch51[38]'(by decide), batch51[39]'(by decide), batch52[19]'(by decide), batch53[49]'(by decide), batch53[50]'(by decide),
  batch53[54]'(by decide), batch53[63]'(by decide), batch54[27]'(by decide), batch54[35]'(by decide), batch54[56]'(by decide), batch54[57]'(by decide),
  batch54[62]'(by decide), batch55[9]'(by decide), batch57[46]'(by decide), batch57[47]'(by decide), batch57[50]'(by decide), batch57[55]'(by decide),
  batch58[2]'(by decide), batch58[10]'(by decide), batch58[16]'(by decide), batch61[22]'(by decide), batch61[23]'(by decide), batch61[25]'(by decide),
  batch61[34]'(by decide), batch61[59]'(by decide), batch63[15]'(by decide), batch63[17]'(by decide), batch63[26]'(by decide), batch64[17]'(by decide),
  batch64[30]'(by decide), batch82[18]'(by decide), batch86[35]'(by decide), batch86[52]'(by decide), batch92[40]'(by decide), batch92[42]'(by decide),
  batch93[7]'(by decide), batch94[1]'(by decide), batch98[0]'(by decide)
]
  ears := #[]
  accepted := localKeys275.contains
  exactCore := true

private def localIndex275 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901592535575, 2, [0, 1, 3, 4, 6], 23⟩, ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17905853948439, 3, [0, 1, 4, 7], 22⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨22299672592919, 2, [0, 2, 6, 7, 8], 14⟩, ⟨22300679225879, 3, [5, 7, 8, 9], 15⟩,
  ⟨26699799478807, 3, [0, 4, 8], 17⟩, ⟨26701946962455, 3, [0, 5, 8], 15⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17901559247383, 3, [0, 1, 4, 9], 33⟩, ⟨17901559501367, 2, [0, 3, 4, 5, 9], 26⟩, ⟨17901559763479, 2, [0, 3, 4, 5, 9], 26⟩,
  ⟨17901609308695, 3, [0, 6, 8, 9], 26⟩, ⟨17901659640343, 3, [0, 6, 8, 9], 30⟩, ⟨17902632981015, 3, [0, 4, 9], 15⟩, ⟨17902633239071, 2, [0, 1, 3, 4, 5], 26⟩, ⟨17902633243159, 3, [0, 5, 7, 9], 29⟩, ⟨17902666273303, 3, [0, 8, 9], 15⟩,
  ⟨17905853944351, 3, [1, 7, 9], 15⟩, ⟨17905854202423, 3, [0, 5, 7, 9], 39⟩, ⟨17905854206487, 2, [0, 4, 5, 7, 9], 21⟩, ⟨17905870717495, 3, [1, 5, 6, 9], 34⟩, ⟨17905870721559, 2, [0, 1, 5, 6, 9], 21⟩, ⟨17905887498775, 2, [0, 3, 6, 7, 9], 21⟩,
  ⟨17905921049143, 3, [0, 6, 9], 24⟩, ⟨17905921053207, 3, [0, 6, 9], 35⟩, ⟨17908001427991, 3, [0, 7, 9], 23⟩, ⟨17910165684767, 3, [0, 1, 6], 23⟩, ⟨17910165684791, 3, [0, 1, 6, 9], 29⟩, ⟨17910165688855, 3, [0, 4, 6, 9], 30⟩,
  ⟨17911222649375, 3, [0, 1, 2, 9], 22⟩, ⟨17914443878935, 3, [0, 7, 9], 21⟩, ⟨17918739108375, 3, [0, 4, 7, 9], 31⟩, ⟨17918755619359, 2, [0, 1, 4, 7, 9], 19⟩, ⟨17918755619383, 3, [0, 4, 7], 26⟩, ⟨17918755623447, 2, [0, 1, 5, 6, 7], 19⟩,
  ⟨17923033809439, 3, [1, 7, 9], 24⟩, ⟨17923033813527, 3, [0, 7, 9], 17⟩, ⟨18451314790967, 3, [1, 4, 9], 21⟩, ⟨18451315053079, 2, [0, 1, 4, 5, 6], 18⟩, ⟨18451331568151, 3, [0, 4, 9], 26⟩, ⟨18451348345367, 2, [0, 4, 6, 8, 9], 18⟩,
  ⟨18451381899799, 3, [0, 6, 8], 19⟩, ⟨18452388532759, 3, [0, 8, 9], 21⟩, ⟨19001087377951, 3, [1, 6, 8], 19⟩, ⟨19001087377975, 3, [0, 8, 9], 19⟩, ⟨19001087382039, 3, [0, 8, 9], 26⟩, ⟨19001137713687, 3, [0, 6, 8], 24⟩,
  ⟨19002144342583, 2, [0, 3, 7, 8, 9], 17⟩, ⟨19002144346647, 3, [0, 5, 9], 19⟩, ⟨20100582494743, 2, [0, 1, 4, 8, 9], 16⟩, ⟨20100615782935, 3, [0, 2, 8, 9], 18⟩, ⟨20101655970335, 3, [0, 1, 9], 24⟩, ⟨20101655970359, 3, [4, 7, 8, 9], 25⟩,
  ⟨20101655974423, 3, [6, 7, 9], 15⟩, ⟨20101655978519, 3, [4, 6, 7, 9], 22⟩, ⟨20101672747543, 3, [7, 8, 9], 23⟩, ⟨20101723079191, 2, [4, 6, 7, 8, 9], 16⟩, ⟨20102729716247, 3, [0, 4, 6], 24⟩, ⟨20104877199895, 3, [7, 8, 9], 17⟩,
  ⟨20110245904919, 3, [4, 6, 7, 9], 31⟩, ⟨20118835839511, 2, [0, 2, 6, 7, 9], 16⟩, ⟨22299605488159, 3, [1, 4, 9], 17⟩, ⟨22299605496343, 3, [0, 4, 7, 8], 20⟩, ⟨22299622261303, 3, [1, 4, 8], 21⟩, ⟨22299622265367, 3, [4, 8, 9], 16⟩,
  ⟨22303900455447, 2, [0, 5, 7, 8, 9], 15⟩, ⟨22318932836887, 3, [0, 1, 5, 7], 21⟩, ⟨26697651999263, 3, [1, 6, 8], 15⟩, ⟨26697651999287, 3, [0, 8, 9], 24⟩, ⟨26697668776471, 3, [0, 6, 8], 15⟩, ⟨26715905606167, 2, [5, 6, 7, 8, 9], 14⟩,
  ⟨17901642871319, 3, [0, 1, 4, 6], 31⟩, ⟨17902632727071, 3, [0, 1, 4, 9], 40⟩, ⟨17902632727095, 3, [0, 1, 4, 9], 26⟩, ⟨17902632981023, 3, [0, 1, 9], 37⟩, ⟨17902649496095, 3, [1, 4, 9], 15⟩, ⟨17902649496119, 3, [0, 4, 9], 15⟩,
  ⟨17902649504279, 3, [0, 4, 9], 24⟩, ⟨17902649758231, 3, [0, 4, 9], 26⟩, ⟨17902666273311, 3, [1, 8, 9], 26⟩, ⟨17902666535447, 3, [0, 5, 8, 9], 40⟩, ⟨17902699827743, 2, [0, 1, 4, 6, 9], 24⟩, ⟨17902699827767, 3, [0, 4, 6, 9], 22⟩,
  ⟨17902699835927, 3, [0, 4, 6, 9], 22⟩, ⟨17902716604951, 3, [0, 6, 9], 24⟩, ⟨17904780202527, 3, [1, 4, 9], 24⟩, ⟨17904780202551, 3, [0, 1, 7, 9], 25⟩, ⟨17904780210711, 3, [0, 4, 9], 24⟩, ⟨17904780464663, 3, [0, 4, 7, 9], 29⟩,
  ⟨17904796979735, 3, [0, 4, 9], 24⟩, ⟨17904813756951, 3, [0, 7, 8, 9], 33⟩, ⟨17904847311383, 3, [0, 6, 7, 9], 22⟩, ⟨17911222661655, 3, [0, 4, 6, 9], 21⟩, ⟨17911222911543, 3, [0, 4, 7, 9], 24⟩, ⟨17911222915607, 3, [0, 6, 7, 9], 36⟩,
  ⟨17911289762327, 3, [4, 6, 7, 9], 26⟩, ⟨17913370137111, 3, [0, 6, 7, 9], 24⟩, ⟨17919812588063, 3, [0, 1, 9], 24⟩, ⟨17919812596247, 3, [0, 4, 7, 9], 22⟩, ⟨17919879696919, 3, [6, 7, 9], 24⟩, ⟨17927328780855, 3, [0, 6, 7, 9], 35⟩,
  ⟨17928402522647, 3, [0, 6, 7, 9], 27⟩, ⟨22300679229975, 3, [0, 7, 9], 19⟩, ⟨26698725749271, 2, [0, 4, 6, 8, 9], 15⟩, ⟨26698792849943, 3, [6, 8, 9], 24⟩, ⟨17902649504311, 3, [0, 1, 4, 9], 40⟩, ⟨17902649758231, 3, [0, 1, 4, 9], 42⟩,
  ⟨17902716604983, 3, [0, 4, 6, 9], 31⟩, ⟨17914443878935, 3, [0, 6, 7, 9], 41⟩, ⟨26701946962455, 3, [0, 2, 5, 8], 22⟩
]

private theorem localIndexSound275 : checkSeedIndex localPlan275 localIndex275 = true :=
  index_of_summary_map localPlan275 (by decide +kernel)

private def localTags275 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 397491092386614062587308196868633082652393795658537107489, 398167634649521122709353198271538791145689413448381829223, 398071853676812057708198372324425146570536377847527444529,
  392989393952332275003314886162919627524496558992778793009, 395294117819810123433153070794691120660374459972918644802, 397880291734159220110506517699748286486038738733973438496, 397018197226210203039177630014925298905227099111208718385,
  4118643150060188369397556847851211903877071119721762859, 394719503513842667074096695217768519190125187301928140847, 397209824935275700230736358373058789156224516446939447322, 402190296600434292924911316158264555779419660742686216241,
  3160818821779622307883595498244807119357680804552577075, 396156150946208204486378923925966522835389133917669228578, 2969248110027757063384221773453655518317010355327143971, 396060374359275206884688272084415343151808537784838324256,
  2394559359065967588034734515570657128122972238008750112, 402280148168831726207112365015018376950185147027913900058, 394719491821828176671951096810807743414810403448945053759, 1819864762099021543601222520188211987064583205119070296,
  4118643150060188369397556847851211903877053527262560280, 4501768496800599000376152050360849137072589437474766895, 4501768496800599000376152045404253092183761494454243397, 4022860717232131899340382852402691812140847335421186056,
  395862815783903027787250340503585275441045258070746136619, 2496418807136516819862845838343644060525279024566833218, 402190385752034170109989326583039351472683842290965282847, 393085174923636393056962282852116521849617207168343216179,
  3065036388862362878263606801774992790181345041151496295, 396635066033418663393690393227726847861006467021972570145, 2490341791983227038854871839985745523311308127279910950, 402190385751967267874393734713614744317865897206447341599,
  1730058502928459103179294205099534307873506288557101106, 1819864762097626364779451147109696236432290257529470995, 4118643150060188369397556847851211903877053527262560280, 3831295851486814638601576215597861656972110846415339567,
  400562052241725415269421082332229473897022663944349286441, 4022860717232131899340382847367440085295850725938565202, 400179010200288417708014537822299344095275910178982854699, 1163318363736186490892
]

private theorem localCoverage275 :
    indexedCliqueCoverage localPlan275 localIndex275 17902632718855 34977393439295 localTags275 = true := by decide +kernel

theorem localCovered275 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902632718855 x) (upper : packedSubset x 34977393439295)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan275 localIndex275 localIndexSound275
    localCoverage275 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows275 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8

namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys276 : List Nat := [17902632719127, 17902632719135, 17904780202775, 26698742518551]

private def localRows276 : List LiftReceipt := [liftRows127[27]'(by decide), liftRows127[30]'(by decide), liftRows127[28]'(by decide), liftRows127[29]'(by decide)]

private theorem alignedRows276 :
    localRows276.map (fun row => row.record.core) = localKeys276 := by rfl

private def localPlan276 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch1[24]'(by decide), batch1[31]'(by decide), batch3[28]'(by decide), batch8[51]'(by decide), batch9[55]'(by decide), batch13[61]'(by decide),
  batch14[19]'(by decide), batch14[21]'(by decide), batch15[20]'(by decide), batch16[43]'(by decide), batch16[63]'(by decide), batch17[43]'(by decide),
  batch20[22]'(by decide), batch20[36]'(by decide), batch20[57]'(by decide), batch21[52]'(by decide), batch21[62]'(by decide), batch27[34]'(by decide),
  batch27[36]'(by decide), batch28[29]'(by decide), batch29[8]'(by decide), batch31[12]'(by decide), batch31[31]'(by decide), batch31[63]'(by decide),
  batch32[2]'(by decide), batch34[15]'(by decide), batch34[28]'(by decide), batch34[46]'(by decide), batch34[47]'(by decide), batch34[50]'(by decide),
  batch35[3]'(by decide), batch36[43]'(by decide), batch37[8]'(by decide), batch38[61]'(by decide), batch38[62]'(by decide), batch42[2]'(by decide),
  batch46[62]'(by decide), batch51[33]'(by decide), batch52[17]'(by decide), batch52[20]'(by decide), batch53[47]'(by decide), batch53[48]'(by decide),
  batch53[51]'(by decide), batch54[29]'(by decide), batch54[53]'(by decide), batch54[59]'(by decide), batch56[21]'(by decide), batch61[18]'(by decide),
  batch61[21]'(by decide), batch62[4]'(by decide), batch62[5]'(by decide), batch63[16]'(by decide), batch63[40]'(by decide), batch80[58]'(by decide),
  batch82[15]'(by decide), batch86[51]'(by decide), batch93[2]'(by decide), batch97[61]'(by decide)
]
  ears := #[]
  accepted := localKeys276.contains
  exactCore := true

private def localIndex276 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨22299672592919, 2, [0, 2, 6, 7, 8], 14⟩, ⟨26699799478807, 3, [0, 4, 8], 17⟩, ⟨17901559501367, 2, [0, 3, 4, 5, 9], 26⟩, ⟨17901609304855, 3, [0, 6, 8, 9], 28⟩, ⟨17901642859287, 3, [0, 6, 8, 9], 30⟩, ⟨17902632723223, 2, [0, 1, 3, 4, 9], 28⟩,
  ⟨17902633239071, 2, [0, 1, 3, 4, 5], 26⟩, ⟨17902633243159, 3, [0, 5, 7, 9], 29⟩, ⟨17903706456887, 3, [0, 3, 4, 9], 29⟩, ⟨17903723234071, 3, [0, 8, 9], 32⟩, ⟨17903773565719, 3, [0, 6, 9], 24⟩, ⟨17905853944599, 3, [0, 3, 7, 9], 29⟩,
  ⟨17910165685015, 2, [0, 1, 4, 6, 9], 20⟩, ⟨17910216016663, 3, [0, 6, 9], 24⟩, ⟨17911222649375, 3, [0, 1, 2, 9], 22⟩, ⟨17918755619607, 2, [0, 5, 6, 7, 9], 19⟩, ⟨17918805951255, 3, [0, 7, 9], 24⟩, ⟨18451314790967, 3, [1, 4, 9], 21⟩,
  ⟨18451314791191, 3, [0, 4, 6], 19⟩, ⟨18451331568151, 3, [0, 4, 9], 26⟩, ⟨18452388532759, 3, [0, 8, 9], 21⟩, ⟨19001087378199, 2, [0, 2, 6, 8, 9], 17⟩, ⟨19001137713687, 3, [0, 6, 8], 24⟩, ⟨19002144342583, 2, [0, 3, 7, 8, 9], 17⟩,
  ⟨19002144342807, 3, [0, 3, 5, 9], 25⟩, ⟨20100599005975, 3, [6, 8, 9], 25⟩, ⟨20100649337623, 3, [0, 6, 8], 24⟩, ⟨20101655970335, 3, [0, 1, 9], 24⟩, ⟨20101655970359, 3, [4, 7, 8, 9], 25⟩, ⟨20101655970583, 3, [0, 8, 9], 17⟩,
  ⟨20102729712407, 2, [0, 1, 6, 7, 9], 16⟩, ⟨22299605488159, 3, [1, 4, 9], 17⟩, ⟨22299622261527, 3, [4, 5, 8], 23⟩, ⟨26697651999287, 3, [0, 8, 9], 24⟩, ⟨26697651999511, 3, [0, 6, 8], 15⟩, ⟨17901559239455, 3, [1, 4, 5, 9], 32⟩,
  ⟨17901592531743, 3, [1, 8, 9], 30⟩, ⟨17902632719159, 3, [0, 3, 4, 9], 15⟩, ⟨17902632977207, 3, [0, 1, 5, 9], 32⟩, ⟨17902632981271, 3, [0, 4, 7, 9], 33⟩, ⟨17902649492255, 2, [0, 1, 3, 4, 9], 26⟩, ⟨17902649492279, 3, [0, 4, 8, 9], 28⟩,
  ⟨17902649496343, 3, [0, 6, 9], 15⟩, ⟨17902666273559, 3, [0, 5, 8, 9], 36⟩, ⟨17902699823903, 2, [0, 1, 4, 5, 6], 24⟩, ⟨17902699827991, 3, [0, 6, 9], 15⟩, ⟨17903706460959, 3, [1, 4, 9], 28⟩, ⟨17911222649655, 3, [0, 1, 3, 9], 24⟩,
  ⟨17911222653719, 3, [0, 6, 7, 9], 24⟩, ⟨17918738846495, 3, [1, 7, 9], 26⟩, ⟨17918738846519, 3, [0, 3, 4, 9], 21⟩, ⟨17919812588311, 3, [0, 5, 6, 7], 19⟩, ⟨17920886330135, 3, [0, 7, 9], 23⟩, ⟨22299605488439, 3, [0, 3, 4, 7], 21⟩,
  ⟨22300679226135, 3, [5, 7, 8, 9], 29⟩, ⟨26698792846103, 3, [0, 6, 8, 9], 22⟩, ⟨17902699828023, 3, [0, 4, 6, 9], 24⟩, ⟨26697651999519, 3, [1, 6, 8], 19⟩
]

private theorem localIndexSound276 : checkSeedIndex localPlan276 localIndex276 = true :=
  index_of_summary_map localPlan276 (by decide +kernel)

private def localTags276 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 394623630559769868942133460563579804670559828600416239649, 3927078284404074068174510355491611255537345677293457426, 2975212590067877296695070544729166192322948362580721706,
  394815150118852926941527423521914567592652831301405048864, 3160818821779622307883597874991759334540909405596291094, 394144714010589457735351334014461913420487883774696554530, 1819864762099020182591178218694379523408401142924447759,
  4118643150060188369397556847851211903877053527262560280, 397682638252772571857944153896711042108618148587572891685, 1819864762097626364779451147104861049633392265655947272, 4118643150060188369397556847851211903877053527262560280,
  395773024137765431782459936857572959100282591068250767407, 1163299223265970884648
]

private theorem localCoverage276 :
    indexedCliqueCoverage localPlan276 localIndex276 17902632719111 34977393439551 localTags276 = true := by decide +kernel

theorem localCovered276 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902632719111 x) (upper : packedSubset x 34977393439551)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan276 localIndex276 localIndexSound276
    localCoverage276 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows276 kept (equal rfl ▸ correct) noClique

private def localKeys277 : List Nat := [17902632718999, 17902632719255, 17919812588183]

private def localRows277 : List LiftReceipt := [liftRows127[31]'(by decide), liftRows128[1]'(by decide), liftRows128[0]'(by decide)]

private theorem alignedRows277 :
    localRows277.map (fun row => row.record.core) = localKeys277 := by rfl

private def localPlan277 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch1[50]'(by decide), batch2[60]'(by decide), batch3[2]'(by decide), batch3[30]'(by decide), batch6[50]'(by decide), batch6[57]'(by decide),
  batch13[58]'(by decide), batch15[22]'(by decide), batch15[32]'(by decide), batch16[62]'(by decide), batch17[42]'(by decide), batch27[30]'(by decide),
  batch27[35]'(by decide), batch29[5]'(by decide), batch32[1]'(by decide), batch34[49]'(by decide), batch38[56]'(by decide), batch39[63]'(by decide),
  batch47[0]'(by decide), batch47[41]'(by decide), batch51[30]'(by decide), batch51[31]'(by decide), batch51[40]'(by decide), batch54[28]'(by decide),
  batch54[58]'(by decide), batch61[19]'(by decide), batch61[20]'(by decide), batch62[6]'(by decide), batch64[18]'(by decide), batch82[15]'(by decide),
  batch82[18]'(by decide), batch86[32]'(by decide)
]
  ears := #[]
  accepted := localKeys277.contains
  exactCore := true

private def localIndex277 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901558981527, 2, [0, 3, 4, 5, 6], 28⟩, ⟨17901559235479, 3, [0, 3, 5, 9], 35⟩, ⟨17901559239319, 2, [0, 3, 4, 5, 9], 27⟩, ⟨17901559501463, 3, [0, 3, 5, 9], 33⟩, ⟨17901575750551, 3, [0, 3, 8, 9], 35⟩, ⟨17901575754391, 3, [0, 8, 9], 28⟩,
  ⟨17902632718991, 3, [1, 2, 3, 9], 33⟩, ⟨17903706456983, 3, [0, 3, 7, 9], 35⟩, ⟨17903706460823, 3, [0, 7, 9], 23⟩, ⟨17903773565591, 2, [3, 4, 5, 6, 9], 22⟩, ⟨17905853944471, 3, [0, 3, 7, 9], 31⟩, ⟨18451314787223, 3, [1, 3, 8], 21⟩,
  ⟨18451314791063, 3, [0, 4, 9], 19⟩, ⟨18452388528791, 3, [2, 9], 25⟩, ⟨19002144342679, 3, [0, 3, 5, 9], 33⟩, ⟨20101655970455, 2, [3, 4, 7, 8, 9], 16⟩, ⟨26697651995543, 3, [0, 3, 8, 9], 17⟩, ⟨26714831864471, 2, [0, 2, 7, 8, 9], 14⟩,
  ⟨17901592531863, 3, [0, 3, 6, 9], 29⟩, ⟨17901626086295, 3, [0, 3, 5, 6], 26⟩, ⟨17902632719007, 3, [0, 1, 4, 9], 35⟩, ⟨17902632719031, 3, [0, 1, 3, 9], 31⟩, ⟨17902632727191, 3, [0, 3, 4, 9], 40⟩, ⟨17902666273431, 3, [3, 5, 6, 9], 27⟩,
  ⟨17902699827863, 3, [0, 3, 6, 9], 22⟩, ⟨17911222649751, 3, [0, 3, 7, 9], 27⟩, ⟨17911222653591, 3, [3, 4, 7, 9], 17⟩, ⟨17918738846615, 3, [0, 5, 6, 7], 25⟩, ⟨17927328780951, 3, [0, 3, 7, 9], 23⟩, ⟨22300679226135, 3, [5, 7, 8, 9], 29⟩,
  ⟨22300679229975, 3, [0, 7, 9], 19⟩, ⟨26698725741207, 3, [6, 8, 9], 24⟩
]

private theorem localIndexSound277 : checkSeedIndex localPlan277 localIndex277 = true :=
  index_of_summary_map localPlan277 (by decide +kernel)

private def localTags277 : Array Nat :=
  #[
  2969248110027757063383897408405693854028420031537414152, 393761603279020137277718696773827435223219151497678880800, 393665800385170542103453666208672467286923954450059759630, 393091107249793044296624790566354542497680526704438808589,
  389140979293226767876129172719601612431625997762166815, 2490341791983227017628437837893518433516408451173191686, 395102516325267825625001793093688807038858894203124973599, 392420630219617540421445646815926019768974885433226694671,
  75927953217760431247360
]

private theorem localCoverage277 :
    indexedCliqueCoverage localPlan277 localIndex277 17902632718983 34977393439679 localTags277 = true := by decide +kernel

theorem localCovered277 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902632718983 x) (upper : packedSubset x 34977393439679)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan277 localIndex277 localIndexSound277
    localCoverage277 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows277 kept (equal rfl ▸ correct) noClique

private def localKeys278 : List Nat := []

private def localRows278 : List LiftReceipt := []

private theorem alignedRows278 :
    localRows278.map (fun row => row.record.core) = localKeys278 := by rfl

private def localPlan278 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch51[30]'(by decide), batch51[32]'(by decide)
]
  ears := #[]
  accepted := localKeys278.contains
  exactCore := true

private def localIndex278 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17902632719007, 3, [0, 1, 4, 9], 35⟩, ⟨17902632718935, 3, [0, 2, 3, 9], 33⟩
]

private theorem localIndexSound278 : checkSeedIndex localPlan278 localIndex278 = true :=
  index_of_summary_map localPlan278 (by decide +kernel)

private def localTags278 : Array Nat :=
  #[
  103857960118140016230076855851665714755160324767751
]

private theorem localCoverage278 :
    indexedCliqueCoverage localPlan278 localIndex278 17902632718919 34977393439743 localTags278 = true := by decide +kernel

theorem localCovered278 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902632718919 x) (upper : packedSubset x 34977393439743)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan278 localIndex278 localIndexSound278
    localCoverage278 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows278 kept (equal rfl ▸ correct) noClique

private def localKeys279 : List Nat := [17902632716815, 17902632716823, 17902632716855, 17902632725015, 17902632978967, 17902666271255, 17902666533399, 17902699825687, 17902699833879, 17911222651415, 17911222651447, 17911222659607, 17911289760279, 17911289768471, 17919812586007, 17919812594199, 17919812848151, 17928402520599]

private def localRows279 : List LiftReceipt := [liftRows128[19]'(by decide), liftRows128[2]'(by decide), liftRows128[17]'(by decide), liftRows128[12]'(by decide), liftRows128[9]'(by decide), liftRows128[8]'(by decide), liftRows128[11]'(by decide), liftRows128[6]'(by decide), liftRows128[15]'(by decide), liftRows128[4]'(by decide), liftRows128[18]'(by decide), liftRows128[14]'(by decide), liftRows128[7]'(by decide), liftRows128[16]'(by decide), liftRows128[3]'(by decide), liftRows128[13]'(by decide), liftRows128[10]'(by decide), liftRows128[5]'(by decide)]

private theorem alignedRows279 :
    localRows279.map (fun row => row.record.core) = localKeys279 := by rfl

private def localPlan279 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[1]'(by decide), batch0[30]'(by decide), batch0[34]'(by decide), batch0[50]'(by decide), batch0[51]'(by decide), batch1[0]'(by decide),
  batch1[8]'(by decide), batch1[14]'(by decide), batch1[24]'(by decide), batch1[26]'(by decide), batch1[28]'(by decide), batch1[33]'(by decide),
  batch1[52]'(by decide), batch3[22]'(by decide), batch3[23]'(by decide), batch3[35]'(by decide), batch6[63]'(by decide), batch7[22]'(by decide),
  batch8[63]'(by decide), batch10[1]'(by decide), batch13[52]'(by decide), batch13[62]'(by decide), batch14[16]'(by decide), batch14[20]'(by decide),
  batch14[46]'(by decide), batch14[47]'(by decide), batch14[53]'(by decide), batch14[58]'(by decide), batch15[61]'(by decide), batch17[0]'(by decide),
  batch17[1]'(by decide), batch17[31]'(by decide), batch17[32]'(by decide), batch17[56]'(by decide), batch17[59]'(by decide), batch18[39]'(by decide),
  batch18[50]'(by decide), batch19[10]'(by decide), batch20[0]'(by decide), batch20[59]'(by decide), batch21[25]'(by decide), batch22[0]'(by decide),
  batch22[12]'(by decide), batch27[31]'(by decide), batch27[40]'(by decide), batch28[38]'(by decide), batch28[49]'(by decide), batch29[7]'(by decide),
  batch29[9]'(by decide), batch29[13]'(by decide), batch29[19]'(by decide), batch29[47]'(by decide), batch31[63]'(by decide), batch32[3]'(by decide),
  batch34[24]'(by decide), batch34[30]'(by decide), batch34[47]'(by decide), batch34[51]'(by decide), batch34[52]'(by decide), batch37[32]'(by decide),
  batch39[34]'(by decide), batch39[59]'(by decide), batch52[18]'(by decide), batch52[21]'(by decide), batch54[25]'(by decide), batch61[23]'(by decide),
  batch61[24]'(by decide), batch61[31]'(by decide), batch64[21]'(by decide), batch82[17]'(by decide)
]
  ears := #[]
  accepted := localKeys279.contains
  exactCore := true

private def localIndex279 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901558975023, 3, [1, 3, 4, 6], 32⟩, ⟨17901592535575, 2, [0, 1, 3, 4, 6], 23⟩, ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17905853942287, 3, [3, 7, 9], 24⟩, ⟨17905853948439, 3, [0, 1, 4, 7], 22⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩,
  ⟨18451314788879, 3, [1, 4, 8], 24⟩, ⟨19001070602767, 3, [2, 3, 8], 21⟩, ⟨22299672592919, 2, [0, 2, 6, 7, 8], 14⟩, ⟨22300679225879, 3, [5, 7, 8, 9], 15⟩, ⟨26697651997199, 3, [6, 7, 8], 15⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩,
  ⟨17901558983223, 3, [0, 1, 4, 9], 35⟩, ⟨17901559499319, 2, [0, 3, 4, 5, 9], 26⟩, ⟨17901559499279, 3, [3, 5, 9], 33⟩, ⟨17901559507479, 2, [3, 4, 5, 6, 7], 26⟩, ⟨17901575760407, 2, [0, 1, 3, 4, 6], 25⟩, ⟨17901576014343, 2, [0, 1, 3, 4, 6], 25⟩,
  ⟨17901626083895, 3, [0, 3, 4, 6], 25⟩, ⟨17901659638295, 3, [0, 3, 4, 6], 25⟩, ⟨17902632716831, 2, [0, 1, 2, 4, 9], 30⟩, ⟨17902632725007, 2, [0, 1, 3, 4, 6], 28⟩, ⟨17902632978959, 3, [1, 4, 9], 35⟩, ⟨17902633241111, 3, [0, 3, 4, 5], 29⟩,
  ⟨17902649494031, 3, [6, 8, 9], 30⟩, ⟨17902649494039, 3, [4, 6, 8, 9], 30⟩, ⟨17902666271247, 2, [0, 1, 3, 8, 9], 24⟩, ⟨17902699825679, 3, [1, 4, 6, 9], 22⟩, ⟨17903706726935, 3, [0, 1, 4], 24⟩, ⟨17903773567503, 3, [4, 6, 9], 30⟩,
  ⟨17903773567511, 3, [0, 4, 6, 9], 33⟩, ⟨17904780200463, 3, [6, 7, 9], 28⟩, ⟨17904780200471, 3, [0, 4, 7, 9], 24⟩, ⟨17905854202423, 3, [0, 5, 7, 9], 39⟩, ⟨17905854204439, 3, [0, 4, 5, 7], 35⟩, ⟨17905887496727, 3, [0, 3, 9], 23⟩,
  ⟨17905921051159, 3, [0, 6, 9], 24⟩, ⟨17906927684119, 3, [0, 3, 7, 9], 35⟩, ⟨17910149177879, 3, [0, 4, 9], 24⟩, ⟨17911222651407, 3, [1, 2, 4, 9], 26⟩, ⟨17918738844215, 3, [0, 3, 6, 7], 25⟩, ⟨17918805953047, 3, [3, 4, 6, 7], 17⟩,
  ⟨17919812585999, 2, [0, 1, 3, 6, 7], 19⟩, ⟨18451314788919, 2, [0, 1, 4, 8, 9], 18⟩, ⟨18451314797079, 3, [0, 2, 4], 19⟩, ⟨18451348343319, 3, [6, 7, 8], 20⟩, ⟨18451381897751, 3, [6, 7, 8], 19⟩, ⟨18452388530711, 3, [6, 7, 9], 19⟩,
  ⟨18452388536855, 2, [0, 1, 7, 8, 9], 18⟩, ⟨18452388790807, 2, [0, 1, 7, 8, 9], 18⟩, ⟨18452455637527, 2, [1, 6, 7, 8, 9], 18⟩, ⟨18459904723479, 3, [4, 6, 7], 21⟩, ⟨19002144342583, 2, [0, 3, 7, 8, 9], 17⟩, ⟨19002144344599, 2, [0, 3, 7, 8, 9], 17⟩,
  ⟨20100615782935, 3, [0, 2, 8, 9], 18⟩, ⟨20100649339415, 3, [0, 3, 4, 6], 22⟩, ⟨20101655970359, 3, [4, 7, 8, 9], 25⟩, ⟨20101655972367, 3, [6, 7, 9], 21⟩, ⟨20101655972375, 3, [0, 2, 6, 9], 26⟩, ⟨22300679225871, 3, [5, 7, 8, 9], 15⟩,
  ⟨26697685551639, 3, [0, 3, 6, 8], 20⟩, ⟨26698725739031, 3, [6, 8, 9], 19⟩, ⟨17902632978983, 3, [0, 4, 9], 15⟩, ⟨17902632987159, 3, [0, 1, 4, 5], 21⟩, ⟨17902666271287, 3, [0, 3, 8, 9], 36⟩, ⟨17911222911543, 3, [0, 4, 7, 9], 24⟩,
  ⟨17911222913559, 3, [0, 4, 7, 9], 32⟩, ⟨17911256205847, 3, [0, 3, 6, 9], 32⟩, ⟨17927328786967, 3, [3, 4, 6, 7], 17⟩, ⟨22300679227927, 3, [5, 7, 8, 9], 25⟩
]

private theorem localIndexSound279 : checkSeedIndex localPlan279 localIndex279 = true :=
  index_of_summary_map localPlan279 (by decide +kernel)

private def localTags279 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 397401321110133250747782621281119295026921587671390355489, 396826627975893095029710926434448723958590421858274185263, 396826627975893095029451311591521982577163897041813176354,
  395868815339737132362374293930292260853743104866816360487, 398161566402754649900274307379551921019209785637045473312, 3262612502655592109799539491965983043244811153694986248, 50578412326889910611442480300617375327898744172503892007,
  4118643150060188369397556847851211903877053527531327524, 394719396915566997654038183810321345611777523868828958767, 3927078284404074068174510350563953649944489787382763543, 4022860717232131920675856747187224011395470566038896682,
  2496294579675733002311576354648756587967721313913471019, 398933819483504590330626061623697219514358606869615869983, 1819864853665884050954206886077352389855734462649012278, 4118643150060188369397556847851211903877053527262560280,
  4501768496800599000376152050368102784225404809924902959, 4501768496800599000376152045404253276652609627905921085, 397880242044486195360693978052371134519616824602517639179, 4022860717232131899340382847367440086450478582395310133,
  396245939669119500001839928052660522545568554497015218219, 393372517837548747217904472919707204821558387192129589256, 2298771171509705348218304174363398476489978943228022792, 393857341866131438476855255618626390406872884873214427161,
  3735507572652208823695905100241729135252973076922306575, 3262597887416210328016161655684287293894099236899323944, 396156146561614086450329873903385819450385597979723038759, 3065036388862362857052744228579423678572069569685360677,
  397305537217163902765586757958481554747627149264171434017, 478910794139999109014380835562963689207176027919880235, 3831295851486814617343983044943342565509482891107762189, 392612244777132144675338952554255526805968443978157785129,
  6015632084507293479576354331045195103928503578333215
]

private theorem localCoverage279 :
    indexedCliqueCoverage localPlan279 localIndex279 17902632716807 34977393437247 localTags279 = true := by decide +kernel

theorem localCovered279 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902632716807 x) (upper : packedSubset x 34977393437247)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan279 localIndex279 localIndexSound279
    localCoverage279 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows279 kept (equal rfl ▸ correct) noClique

private def localKeys280 : List Nat := [17902632717079, 17902632979223, 17902666271511, 17902666533655, 17911222651671, 17919812586263]

private def localRows280 : List LiftReceipt := [liftRows128[20]'(by decide), liftRows128[24]'(by decide), liftRows128[23]'(by decide), liftRows128[25]'(by decide), liftRows128[22]'(by decide), liftRows128[21]'(by decide)]

private theorem alignedRows280 :
    localRows280.map (fun row => row.record.core) = localKeys280 := by rfl

private def localPlan280 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[34]'(by decide), batch1[0]'(by decide), batch1[33]'(by decide), batch1[52]'(by decide), batch1[56]'(by decide), batch3[25]'(by decide),
  batch6[55]'(by decide), batch10[1]'(by decide), batch13[52]'(by decide), batch13[56]'(by decide), batch15[28]'(by decide), batch17[58]'(by decide),
  batch18[38]'(by decide), batch18[49]'(by decide), batch19[10]'(by decide), batch20[36]'(by decide), batch21[44]'(by decide), batch28[38]'(by decide),
  batch29[6]'(by decide), batch29[13]'(by decide), batch29[47]'(by decide), batch29[61]'(by decide), batch30[46]'(by decide), batch32[2]'(by decide),
  batch33[51]'(by decide), batch34[24]'(by decide), batch34[50]'(by decide), batch34[52]'(by decide), batch37[63]'(by decide), batch39[8]'(by decide),
  batch39[34]'(by decide), batch39[59]'(by decide), batch51[25]'(by decide), batch52[17]'(by decide), batch54[55]'(by decide), batch60[7]'(by decide),
  batch60[32]'(by decide), batch64[16]'(by decide), batch81[15]'(by decide), batch81[56]'(by decide), batch82[15]'(by decide)
]
  ears := #[]
  accepted := localKeys280.contains
  exactCore := true

private def localIndex280 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17901558983223, 3, [0, 1, 4, 9], 35⟩, ⟨17901558983447, 3, [0, 1, 4, 9], 38⟩, ⟨17901559499543, 3, [0, 3, 4, 5], 37⟩,
  ⟨17901575752471, 3, [0, 6, 8, 9], 30⟩, ⟨17901659638295, 3, [0, 3, 4, 6], 25⟩, ⟨17902632716831, 2, [0, 1, 2, 4, 9], 30⟩, ⟨17902632717071, 3, [1, 3, 4, 9], 37⟩, ⟨17903706458903, 3, [0, 4, 7, 9], 32⟩, ⟨17905854202647, 3, [0, 5, 7, 9], 37⟩,
  ⟨17905887494935, 3, [0, 3, 5, 9], 27⟩, ⟨17905921049367, 3, [0, 6, 9], 24⟩, ⟨17906927684119, 3, [0, 3, 7, 9], 35⟩, ⟨17910216016663, 3, [0, 6, 9], 24⟩, ⟨17918739104535, 3, [0, 5, 7, 9], 33⟩, ⟨18451348343319, 3, [6, 7, 8], 20⟩,
  ⟨18452388528919, 3, [0, 7, 9], 19⟩, ⟨18452388790807, 2, [0, 1, 7, 8, 9], 18⟩, ⟨18459904723479, 3, [4, 6, 7], 21⟩, ⟨18468494656279, 3, [0, 7, 9], 21⟩, ⟨19001070863127, 3, [0, 5, 7], 21⟩, ⟨19002144342807, 3, [0, 3, 5, 9], 25⟩,
  ⟨20100582490903, 3, [4, 7, 8], 18⟩, ⟨20100615782935, 3, [0, 2, 8, 9], 18⟩, ⟨20101655970583, 3, [0, 8, 9], 17⟩, ⟨20101655972375, 3, [0, 2, 6, 9], 26⟩, ⟨22316785353495, 3, [0, 3, 7, 9], 19⟩, ⟨26697652257559, 3, [5, 8, 9], 16⟩,
  ⟨26697685551639, 3, [0, 3, 6, 8], 20⟩, ⟨26698725739031, 3, [6, 8, 9], 19⟩, ⟨17902632717111, 3, [0, 3, 4, 9], 28⟩, ⟨17902632977207, 3, [0, 1, 5, 9], 32⟩, ⟨17902699825943, 3, [0, 3, 6, 9], 21⟩, ⟨17910149171991, 3, [0, 4, 7, 9], 36⟩,
  ⟨17910182464279, 3, [0, 3, 6, 9], 22⟩, ⟨17927328779031, 3, [3, 6, 7, 9], 27⟩, ⟨22299605748503, 3, [0, 4, 5, 7], 27⟩, ⟨22299639040791, 3, [0, 3, 9], 25⟩, ⟨22300679226135, 3, [5, 7, 8, 9], 29⟩
]

private theorem localIndexSound280 : checkSeedIndex localPlan280 localIndex280 = true :=
  index_of_summary_map localPlan280 (by decide +kernel)

private def localTags280 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 394527845203648627442150779776531521751793699081093775393, 394336278876245568654903804423163835953052462307690876946, 394240497904941454684494234176330993188344195900225552418,
  2969248201038488293303447013989160335330895809706070053, 394719426145553753047120396875818337191255391990930538528, 2394559359067356960912905518510769391176784814831374359, 395096575321022872183557613325251302651972307392678264858,
  3065036388863748167763759030358303970870651543304540198, 394432065693801544888726873123797925244180643387109670945, 395383875850720102279285269035372719957709043665960243219, 75706593133300845580321
]

private theorem localCoverage280 :
    indexedCliqueCoverage localPlan280 localIndex280 17902632717063 34977393437503 localTags280 = true := by decide +kernel

theorem localCovered280 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902632717063 x) (upper : packedSubset x 34977393437503)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan280 localIndex280 localIndexSound280
    localCoverage280 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows280 kept (equal rfl ▸ correct) noClique

private def localKeys281 : List Nat := [17902632716951, 17902699825815, 17911222651543, 17919812586135, 17928402520727]

private def localRows281 : List LiftReceipt := [liftRows128[26]'(by decide), liftRows128[30]'(by decide), liftRows128[28]'(by decide), liftRows128[27]'(by decide), liftRows128[29]'(by decide)]

private theorem alignedRows281 :
    localRows281.map (fun row => row.record.core) = localKeys281 := by rfl

private def localPlan281 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch1[24]'(by decide), batch1[33]'(by decide), batch1[35]'(by decide), batch1[50]'(by decide), batch2[60]'(by decide), batch3[25]'(by decide),
  batch6[50]'(by decide), batch6[53]'(by decide), batch13[55]'(by decide), batch14[15]'(by decide), batch14[20]'(by decide), batch15[22]'(by decide),
  batch15[26]'(by decide), batch18[50]'(by decide), batch19[10]'(by decide), batch21[61]'(by decide), batch27[32]'(by decide), batch32[1]'(by decide),
  batch34[30]'(by decide), batch34[49]'(by decide), batch39[59]'(by decide), batch46[59]'(by decide), batch47[36]'(by decide), batch51[24]'(by decide),
  batch51[26]'(by decide), batch51[27]'(by decide), batch54[26]'(by decide), batch60[44]'(by decide), batch82[17]'(by decide)
]
  ears := #[]
  accepted := localKeys281.contains
  exactCore := true

private def localIndex281 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨22299672592919, 2, [0, 2, 6, 7, 8], 14⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17901558975135, 2, [0, 1, 2, 4, 9], 30⟩, ⟨17901558981527, 2, [0, 3, 4, 5, 6], 28⟩, ⟨17901559235479, 3, [0, 3, 5, 9], 35⟩, ⟨17901559499543, 3, [0, 3, 4, 5], 37⟩,
  ⟨17901575750551, 3, [0, 3, 8, 9], 35⟩, ⟨17901575752343, 3, [3, 6, 8], 26⟩, ⟨17902632716943, 2, [1, 2, 3, 4, 9], 30⟩, ⟨17902632977047, 3, [0, 1, 3, 5], 29⟩, ⟨17902633241111, 3, [0, 3, 4, 5], 29⟩, ⟨17903706456983, 3, [0, 3, 7, 9], 35⟩,
  ⟨17903706458775, 3, [0, 3, 4, 9], 27⟩, ⟨17905921051159, 3, [0, 6, 9], 24⟩, ⟨17906927684119, 3, [0, 3, 7, 9], 35⟩, ⟨17918805951127, 2, [3, 4, 5, 6, 7], 19⟩, ⟨18451314789015, 2, [0, 2, 3, 5, 6], 18⟩, ⟨19002144342679, 3, [0, 3, 5, 9], 33⟩,
  ⟨20100649339415, 3, [0, 3, 4, 6], 22⟩, ⟨20101655970455, 2, [3, 4, 7, 8, 9], 16⟩, ⟨26698725739031, 3, [6, 8, 9], 19⟩, ⟨17901592529815, 3, [0, 3, 5, 6], 27⟩, ⟨17901626084247, 2, [0, 3, 4, 5, 6], 24⟩, ⟨17902632716983, 3, [0, 3, 4, 9], 39⟩,
  ⟨17902632717199, 3, [0, 1, 9], 33⟩, ⟨17902632717207, 3, [0, 3, 4, 5], 23⟩, ⟨17902666271383, 3, [3, 5, 8, 9], 25⟩, ⟨17910216018583, 3, [3, 4, 6, 7], 17⟩, ⟨22300679227927, 3, [5, 7, 8, 9], 25⟩
]

private theorem localIndexSound281 : checkSeedIndex localPlan281 localIndex281 = true :=
  index_of_summary_map localPlan281 (by decide +kernel)

private def localTags281 : Array Nat :=
  #[
  2969248110027757063383897408405693854028420031537414152, 394144724240988026633318610268688454185558664989793910816, 393953149145044845118457568607534800077563072231492292625, 393953149145044838653092597109703994273445531027629019152,
  393857365250536748439505297864182037460436386614488797200, 4501768496800599000376152045404177440928872420667559950, 394905006070861847250776048776110128482908806606529499156, 10158782514026013028224463535910068247998680392214384640,
  2298771080231360411963252728277938891657423869689729047, 394527811588308133177950105256105499164690963032232820761, 4120
]

private theorem localCoverage281 :
    indexedCliqueCoverage localPlan281 localIndex281 17902632716935 34977393437631 localTags281 = true := by decide +kernel

theorem localCovered281 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902632716935 x) (upper : packedSubset x 34977393437631)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan281 localIndex281 localIndexSound281
    localCoverage281 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows281 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8

namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys282 : List Nat := []

private def localRows282 : List LiftReceipt := []

private theorem alignedRows282 :
    localRows282.map (fun row => row.record.core) = localKeys282 := by rfl

private def localPlan282 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch1[34]'(by decide), batch13[53]'(by decide), batch13[54]'(by decide)
]
  ears := #[]
  accepted := localKeys282.contains
  exactCore := true

private def localIndex282 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901558975071, 2, [0, 1, 4, 5, 6], 30⟩, ⟨17902632716879, 2, [1, 2, 3, 4, 9], 30⟩, ⟨17902632716887, 3, [0, 2, 3, 9], 31⟩
]

private theorem localIndexSound282 : checkSeedIndex localPlan282 localIndex282 = true :=
  index_of_summary_map localPlan282 (by decide +kernel)

private def localTags282 : Array Nat :=
  #[
  4405930526064275844835261102451440613724836703488180231, 392324846233966289907165329918037084454316083250393780226, 71
]

private theorem localCoverage282 :
    indexedCliqueCoverage localPlan282 localIndex282 17902632716871 34977393437695 localTags282 = true := by decide +kernel

theorem localCovered282 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902632716871 x) (upper : packedSubset x 34977393437695)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan282 localIndex282 localIndexSound282
    localCoverage282 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows282 kept (equal rfl ▸ correct) noClique

private def localKeys283 : List Nat := [17902632720919, 17902632720951, 17902632983095, 17911222655511, 17911222655543]

private def localRows283 : List LiftReceipt := [liftRows128[31]'(by decide), liftRows129[1]'(by decide), liftRows129[3]'(by decide), liftRows129[0]'(by decide), liftRows129[2]'(by decide)]

private theorem alignedRows283 :
    localRows283.map (fun row => row.record.core) = localKeys283 := by rfl

private def localPlan283 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[1]'(by decide), batch0[34]'(by decide), batch0[50]'(by decide), batch1[8]'(by decide), batch1[14]'(by decide), batch1[33]'(by decide),
  batch1[34]'(by decide), batch1[52]'(by decide), batch1[56]'(by decide), batch3[2]'(by decide), batch3[4]'(by decide), batch3[9]'(by decide),
  batch3[22]'(by decide), batch3[23]'(by decide), batch3[30]'(by decide), batch3[31]'(by decide), batch6[58]'(by decide), batch6[59]'(by decide),
  batch8[4]'(by decide), batch8[63]'(by decide), batch13[52]'(by decide), batch13[53]'(by decide), batch13[54]'(by decide), batch13[59]'(by decide),
  batch13[62]'(by decide), batch14[17]'(by decide), batch15[33]'(by decide), batch17[1]'(by decide), batch17[32]'(by decide), batch17[44]'(by decide),
  batch19[37]'(by decide), batch21[25]'(by decide), batch21[30]'(by decide), batch21[31]'(by decide), batch21[45]'(by decide), batch27[31]'(by decide),
  batch27[37]'(by decide), batch31[63]'(by decide), batch32[3]'(by decide), batch33[52]'(by decide), batch34[47]'(by decide), batch34[51]'(by decide),
  batch34[52]'(by decide), batch36[45]'(by decide), batch38[61]'(by decide), batch39[59]'(by decide), batch41[4]'(by decide), batch41[5]'(by decide),
  batch51[24]'(by decide), batch51[25]'(by decide), batch51[32]'(by decide), batch51[34]'(by decide), batch51[35]'(by decide), batch51[36]'(by decide),
  batch51[37]'(by decide), batch51[40]'(by decide), batch51[41]'(by decide), batch52[17]'(by decide), batch52[20]'(by decide), batch54[25]'(by decide),
  batch54[30]'(by decide), batch54[60]'(by decide), batch54[61]'(by decide), batch57[47]'(by decide), batch60[47]'(by decide), batch61[23]'(by decide),
  batch61[24]'(by decide), batch64[20]'(by decide), batch82[17]'(by decide)
]
  ears := #[]
  accepted := localKeys283.contains
  exactCore := true

private def localIndex283 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901558975023, 3, [1, 3, 4, 6], 32⟩, ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17905853942287, 3, [3, 7, 9], 24⟩, ⟨18451314788879, 3, [1, 4, 8], 24⟩, ⟨19001070602767, 3, [2, 3, 8], 21⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩,
  ⟨17901558975071, 2, [0, 1, 4, 5, 6], 30⟩, ⟨17901558983223, 3, [0, 1, 4, 9], 35⟩, ⟨17901558983447, 3, [0, 1, 4, 9], 38⟩, ⟨17901559239319, 2, [0, 3, 4, 5, 9], 27⟩, ⟨17901559241231, 3, [1, 4, 9], 28⟩, ⟨17901559247383, 3, [0, 1, 4, 9], 33⟩,
  ⟨17901559499319, 2, [0, 3, 4, 5, 9], 26⟩, ⟨17901559499279, 3, [3, 5, 9], 33⟩, ⟨17901559501463, 3, [0, 3, 5, 9], 33⟩, ⟨17901559503383, 2, [0, 3, 4, 5, 9], 26⟩, ⟨17901575756303, 3, [4, 6, 8], 30⟩, ⟨17901575756311, 3, [0, 3, 4, 6], 29⟩,
  ⟨17901592533519, 2, [0, 1, 3, 6, 8], 24⟩, ⟨17901626083895, 3, [0, 3, 4, 6], 25⟩, ⟨17902632716831, 2, [0, 1, 2, 4, 9], 30⟩, ⟨17902632716879, 2, [1, 2, 3, 4, 9], 30⟩, ⟨17902632716887, 3, [0, 2, 3, 9], 31⟩, ⟨17902632720911, 3, [1, 4, 9], 15⟩,
  ⟨17902632725007, 2, [0, 1, 3, 4, 6], 28⟩, ⟨17902632981015, 3, [0, 4, 9], 15⟩, ⟨17903706462735, 3, [4, 6, 9], 28⟩, ⟨17903773567511, 3, [0, 4, 6, 9], 33⟩, ⟨17904780200471, 3, [0, 4, 7, 9], 24⟩, ⟨17905853946391, 3, [0, 3, 7, 9], 41⟩,
  ⟨17910148913679, 3, [4, 6, 7], 24⟩, ⟨17918738844215, 3, [0, 3, 6, 7], 25⟩, ⟨17918738848271, 3, [4, 6, 7], 26⟩, ⟨17918738848279, 3, [0, 3, 6, 7], 17⟩, ⟨17918739108375, 3, [0, 4, 7, 9], 31⟩, ⟨18451314788919, 2, [0, 1, 4, 8, 9], 18⟩,
  ⟨18451314792983, 3, [0, 4, 8], 26⟩, ⟨19002144342583, 2, [0, 3, 7, 8, 9], 17⟩, ⟨19002144344599, 2, [0, 3, 7, 8, 9], 17⟩, ⟨20100582494743, 2, [0, 1, 4, 8, 9], 16⟩, ⟨20101655970359, 3, [4, 7, 8, 9], 25⟩, ⟨20101655972367, 3, [6, 7, 9], 21⟩,
  ⟨20101655972375, 3, [0, 2, 6, 9], 26⟩, ⟨22299605490191, 3, [4, 8, 9], 17⟩, ⟨26697651999287, 3, [0, 8, 9], 24⟩, ⟨26698725739031, 3, [6, 8, 9], 19⟩, ⟨17901558979279, 3, [1, 4, 9], 33⟩, ⟨17901558979407, 3, [1, 4, 5, 6], 37⟩,
  ⟨17902632716983, 3, [0, 3, 4, 9], 39⟩, ⟨17902632717111, 3, [0, 3, 4, 9], 28⟩, ⟨17902632718935, 3, [0, 2, 3, 9], 33⟩, ⟨17902632721039, 3, [1, 4, 9], 33⟩, ⟨17902632721047, 3, [0, 3, 4, 9], 27⟩, ⟨17902632721167, 3, [1, 4, 5, 6], 37⟩,
  ⟨17902632721175, 3, [0, 3, 4, 9], 28⟩, ⟨17902632727191, 3, [0, 3, 4, 9], 40⟩, ⟨17902632729111, 3, [0, 3, 4, 6], 26⟩, ⟨17902632977207, 3, [0, 1, 5, 9], 32⟩, ⟨17902632981271, 3, [0, 4, 7, 9], 33⟩, ⟨17902666271287, 3, [0, 3, 8, 9], 36⟩,
  ⟨17902666275351, 3, [0, 3, 8, 9], 36⟩, ⟨17902699829775, 3, [1, 4, 6, 9], 31⟩, ⟨17902699829783, 3, [0, 4, 6, 9], 21⟩, ⟨17904780202551, 3, [0, 1, 7, 9], 25⟩, ⟨17910216022551, 3, [0, 4, 6, 9], 26⟩, ⟨17911222911543, 3, [0, 4, 7, 9], 24⟩,
  ⟨17911222913559, 3, [0, 4, 7, 9], 32⟩, ⟨17927328782871, 3, [0, 3, 6, 7], 23⟩, ⟨22300679227927, 3, [5, 7, 8, 9], 25⟩
]

private theorem localIndexSound283 : checkSeedIndex localPlan283 localIndex283 = true :=
  index_of_summary_map localPlan283 (by decide +kernel)

private def localTags283 : Array Nat :=
  #[
  2394559359065967566777140790297240270102682377398976518, 396629070861888761041915960352401611835591046514861867034, 3262592041298153875468416946186985596291855150236700740, 398742222556001597385751398696560638727484945493448458279,
  393761584280146960598860999985295770046774536030167765021, 4022860717232131899340382847367440085295850725666455571, 392420666757716008657613366442160062384156657520677027883, 1724076574585969719923004208270935853867902247457853500,
  4022860717232131899340382847367440085295850725666455571, 3927078284404074089432098450602773460010532123456765995, 394144724241190121713388856990947054726086403899649622058, 3735507572652208823695905100241729135252990643607244859,
  398550653305818270686784016213050623877322341566057611304, 1819864762097626364566891732151541179755158611007836189, 394521882185645375036186462014392476430750844903535214616, 393570020875100467431909895740420115816884163105645989931,
  397880220029502735935666678533495447878403724956157874186, 383128269901202021731264376752933960572247751168692232, 9775720012725753362566948330218374152902117126467551278, 4405930526064277886633308565277096462935383804175974407,
  34730308248003791924103017030365641379890
]

private theorem localCoverage283 :
    indexedCliqueCoverage localPlan283 localIndex283 17902632720903 34977393441791 localTags283 = true := by decide +kernel

theorem localCovered283 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902632720903 x) (upper : packedSubset x 34977393441791)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan283 localIndex283 localIndexSound283
    localCoverage283 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows283 kept (equal rfl ▸ correct) noClique

private def localKeys284 : List Nat := []

private def localRows284 : List LiftReceipt := []

private theorem alignedRows284 :
    localRows284.map (fun row => row.record.core) = localKeys284 := by rfl

private def localPlan284 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch13[52]'(by decide), batch13[57]'(by decide), batch41[3]'(by decide), batch51[26]'(by decide), batch51[28]'(by decide), batch51[29]'(by decide)
]
  ears := #[]
  accepted := localKeys284.contains
  exactCore := true

private def localIndex284 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17902632716831, 2, [0, 1, 2, 4, 9], 30⟩, ⟨17902632717847, 3, [0, 3, 4, 6], 31⟩, ⟨17901558976407, 3, [0, 2, 4, 9], 37⟩, ⟨17902632717199, 3, [0, 1, 9], 33⟩, ⟨17902632717967, 3, [1, 4, 9], 33⟩, ⟨17902632718095, 3, [1, 2, 4, 9], 37⟩
]

private theorem localIndexSound284 : checkSeedIndex localPlan284 localIndex284 = true :=
  index_of_summary_map localPlan284 (by decide +kernel)

private def localTags284 : Array Nat :=
  #[
  4310149646058030469134134627769030911325010572927107083, 392707970120118000303859760081649648767436989108475596800, 29605079963075917120485805302601708994563
]

private theorem localCoverage284 :
    indexedCliqueCoverage localPlan284 localIndex284 17902632715783 34977393442815 localTags284 = true := by decide +kernel

theorem localCovered284 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902632715783 x) (upper : packedSubset x 34977393442815)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan284 localIndex284 localIndexSound284
    localCoverage284 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows284 kept (equal rfl ▸ correct) noClique

private def localKeys285 : List Nat := []

private def localRows285 : List LiftReceipt := []

private theorem alignedRows285 :
    localRows285.map (fun row => row.record.core) = localKeys285 := by rfl

private def localPlan285 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  
]
  ears := #[]
  accepted := localKeys285.contains
  exactCore := true

private def localIndex285 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound285 : checkSeedIndex localPlan285 localIndex285 = true :=
  index_of_summary_map localPlan285 (by decide +kernel)

private def localTags285 : Array Nat :=
  #[
  46
]

private theorem localCoverage285 :
    indexedCliqueCoverage localPlan285 localIndex285 17902632845831 34977393566247 localTags285 = true := by decide +kernel

theorem localCovered285 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902632845831 x) (upper : packedSubset x 34977393566247)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan285 localIndex285 localIndexSound285
    localCoverage285 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows285 kept (equal rfl ▸ correct) noClique

private def localKeys286 : List Nat := [17902632845847, 17902633107991, 17902633370135, 17902633632279, 17902649623063, 17902666400279, 17902666662423, 17904780329495, 17904780591639, 17904780853783, 17904813883927, 17904814146071, 17906927813143, 17906928337431, 17911222780439, 17911223042583, 17911256334871, 17911256597015, 17913370264087, 17913370526231, 17913403818519, 17913404080663, 17915517747735, 17919812715031, 17919813239319, 17921960198679, 17921960722967, 17924107682327, 17924108206615, 26698725868055]

private def localRows286 : List LiftReceipt := [liftRows129[4]'(by decide), liftRows129[25]'(by decide), liftRows129[19]'(by decide), liftRows130[1]'(by decide), liftRows129[18]'(by decide), liftRows129[14]'(by decide), liftRows129[29]'(by decide), liftRows129[11]'(by decide), liftRows129[27]'(by decide), liftRows129[23]'(by decide), liftRows129[16]'(by decide), liftRows129[31]'(by decide), liftRows129[8]'(by decide), liftRows129[21]'(by decide), liftRows129[7]'(by decide), liftRows129[26]'(by decide), liftRows129[15]'(by decide), liftRows129[30]'(by decide), liftRows129[13]'(by decide), liftRows129[28]'(by decide), liftRows129[17]'(by decide), liftRows130[0]'(by decide), liftRows129[10]'(by decide), liftRows129[6]'(by decide), liftRows129[20]'(by decide), liftRows129[12]'(by decide), liftRows129[24]'(by decide), liftRows129[9]'(by decide), liftRows129[22]'(by decide), liftRows129[5]'(by decide)]

private theorem alignedRows286 :
    localRows286.map (fun row => row.record.core) = localKeys286 := by rfl

private def localPlan286 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[34]'(by decide), batch0[54]'(by decide), batch1[0]'(by decide), batch1[26]'(by decide), batch1[31]'(by decide), batch1[32]'(by decide),
  batch1[33]'(by decide), batch8[31]'(by decide), batch8[57]'(by decide), batch9[29]'(by decide), batch9[60]'(by decide), batch10[4]'(by decide),
  batch14[60]'(by decide), batch17[62]'(by decide), batch18[30]'(by decide), batch18[42]'(by decide), batch20[28]'(by decide), batch21[57]'(by decide),
  batch22[29]'(by decide), batch28[32]'(by decide), batch28[42]'(by decide), batch29[12]'(by decide), batch30[48]'(by decide), batch31[25]'(by decide),
  batch32[7]'(by decide), batch33[55]'(by decide), batch33[56]'(by decide), batch34[20]'(by decide), batch34[24]'(by decide), batch34[56]'(by decide),
  batch37[13]'(by decide), batch37[20]'(by decide), batch37[40]'(by decide), batch37[60]'(by decide), batch38[2]'(by decide), batch39[30]'(by decide),
  batch39[37]'(by decide), batch39[60]'(by decide), batch40[7]'(by decide), batch46[20]'(by decide), batch54[2]'(by decide), batch54[5]'(by decide),
  batch57[57]'(by decide), batch58[4]'(by decide), batch59[42]'(by decide), batch59[47]'(by decide), batch63[24]'(by decide), batch81[59]'(by decide),
  batch82[24]'(by decide), batch82[25]'(by decide), batch82[35]'(by decide), batch82[39]'(by decide), batch86[43]'(by decide), batch93[42]'(by decide)
]
  ears := #[]
  accepted := localKeys286.contains
  exactCore := true

private def localIndex286 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17910149431831, 3, [5, 6, 7, 9], 25⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨22300679225879, 3, [5, 7, 8, 9], 15⟩, ⟨26699799478807, 3, [0, 4, 8], 17⟩, ⟨26701946962455, 3, [0, 5, 8], 15⟩,
  ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17901593182743, 3, [0, 3, 5, 9], 17⟩, ⟨17901609435671, 2, [0, 4, 5, 8, 9], 24⟩, ⟨17901626737175, 3, [0, 8, 9], 30⟩, ⟨17901642990103, 2, [0, 4, 6, 8, 9], 23⟩, ⟨17901659767319, 3, [5, 6, 8, 9], 34⟩,
  ⟨17902699954711, 2, [0, 6, 7, 8, 9], 23⟩, ⟨17905854333463, 3, [0, 5, 7, 9], 33⟩, ⟨17905870848535, 2, [0, 1, 5, 6, 9], 21⟩, ⟨17905887625751, 3, [0, 3, 5, 9], 29⟩, ⟨17910165815831, 2, [0, 4, 6, 7, 9], 20⟩, ⟨17918755750423, 2, [0, 4, 5, 7, 9], 19⟩,
  ⟨17927328907799, 3, [5, 6, 7, 9], 23⟩, ⟨18451331695127, 3, [0, 4, 8], 19⟩, ⟨18451348472343, 3, [5, 8, 9], 23⟩, ⟨18452388659735, 2, [0, 1, 7, 8, 9], 18⟩, ⟨19001070993943, 3, [0, 5, 7], 21⟩, ⟨19001104286231, 3, [3, 5, 8, 9], 33⟩,
  ⟨19002144473623, 2, [0, 3, 5, 7, 9], 17⟩, ⟨20100582621719, 3, [4, 7, 8], 18⟩, ⟨20100582752791, 3, [0, 5, 7], 17⟩, ⟨20100599136791, 2, [0, 1, 4, 8, 9], 16⟩, ⟨20100615782935, 3, [0, 2, 8, 9], 18⟩, ⟨20101656101399, 3, [7, 8, 9], 25⟩,
  ⟨22299622392343, 2, [0, 4, 5, 8, 9], 15⟩, ⟨22299639562775, 3, [0, 2, 5, 7], 25⟩, ⟨22301753491991, 3, [0, 1, 5, 7], 33⟩, ⟨22308195549719, 3, [5, 7, 8, 9], 27⟩, ⟨22318932836887, 3, [0, 1, 5, 7], 21⟩, ⟨26697668903447, 3, [0, 4, 8, 9], 15⟩,
  ⟨26697685680663, 3, [5, 8, 9], 18⟩, ⟨26698726261271, 2, [5, 6, 7, 8, 9], 14⟩, ⟨26715905606167, 2, [5, 6, 7, 8, 9], 14⟩, ⟨17901576667671, 2, [0, 1, 4, 5, 9], 26⟩, ⟨17902649885207, 2, [0, 1, 4, 5, 9], 26⟩, ⟨17902650147351, 3, [0, 1, 5, 9], 37⟩,
  ⟨17904780984855, 3, [0, 5, 7, 9], 23⟩, ⟨17904797106711, 3, [0, 4, 9], 24⟩, ⟨17908002079255, 3, [0, 1, 3, 7], 25⟩, ⟨17909075296791, 3, [0, 1, 3, 7], 25⟩, ⟨17919812977175, 3, [0, 5, 7, 9], 23⟩, ⟨22299639169559, 3, [3, 5, 8, 9], 33⟩,
  ⟨22300679488023, 3, [5, 7, 8, 9], 19⟩, ⟨22300679750167, 3, [5, 7, 8, 9], 19⟩, ⟨22302826709527, 3, [5, 7, 8, 9], 19⟩, ⟨22304974193175, 3, [5, 7, 9], 17⟩, ⟨26698726130199, 3, [4, 5, 8, 9], 21⟩, ⟨17903740666391, 3, [0, 5, 9], 25⟩
]

private theorem localIndexSound286 : checkSeedIndex localPlan286 localIndex286 = true :=
  index_of_summary_map localPlan286 (by decide +kernel)

private def localTags286 : Array Nat :=
  #[
  3927078284404074068174510350563953649944489787382759442, 4022860717232131920540854731213545511977092183526932522, 4022860717232131899340706420125312612646947770302660651, 3831295851486814638539262552703960167562842493724590123,
  3927078284405463462299890088987299854226649150508367913, 3927078284404074089380174610497966323166319579985805354, 3256601254609069533195293427266057249791366180236886058, 3741474974981969323800019274432641414244781710096465959,
  3735507663729843310068531302859156827400881496763465768, 396635014879902409455596021343408993698110982557815865384, 4501768496800599000376152045404177440928872420400041996, 4118643150060188369397556852765570698264005458090987556,
  3735507572652208844880798905087375012655981241718669359, 3262542349841064745805038821062422857872509657403686952, 392516436036873211002393462851205241929282976314013777959, 4022860717232131899340382847367440085295850725934043151,
  393282717421643102911799133912667613106342408791757094955, 4022860717232131899340382847367440085295850725666459656, 4118643150060188369397880341379712918273704569921798187, 3927078284404074068174832417984320555546485222638157871,
  4022860717232131920540854731213546361677426329006047274, 3735507572652208844808108254407811010843802520825823275, 3831295942542148018230518852023889704263475784474755112, 393186937911550714202921938801308944395154604471809081385,
  394240497904963744179309507498825465475601549310377787418, 3065036388862362857052744228613273306370277769593556994, 394432062771021285165118415208489813188582451189205041185, 394719417376008711176938152698312483655013713379461042197,
  4118643150060188369397556847851211905024926040383098902, 4022860717232131899340708400825748563580469748238123055, 2969248200815480841333716648121832426856353267956252715, 394719437837700656165534926244146213231155439407426764832,
  395485625595467924530562197813628057171933399883655155734, 4022860717232131899340382847367515312264366989363253277, 3927078284404074089281520653264691654603768432014852139, 396156083716173933783259461442112748585390915952153657386,
  4118643150060188369397556847851211903877053527262560280, 393570058783111379801300349231995617629390717714107269167, 395294065114249821347602550929153847372767151663343079424, 1407088855194735718898473459802339706015773
]

private theorem localCoverage286 :
    indexedCliqueCoverage localPlan286 localIndex286 17902632845847 34977393558039 localTags286 = true := by decide +kernel

theorem localCovered286 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902632845847 x) (upper : packedSubset x 34977393558039)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan286 localIndex286 localIndexSound286
    localCoverage286 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows286 kept (equal rfl ▸ correct) noClique

private def localKeys287 : List Nat := [17902632854039]

private def localRows287 : List LiftReceipt := [liftRows130[2]'(by decide)]

private theorem alignedRows287 :
    localRows287.map (fun row => row.record.core) = localKeys287 := by rfl

private def localPlan287 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[30]'(by decide), batch0[34]'(by decide), batch0[51]'(by decide), batch14[22]'(by decide), batch14[60]'(by decide), batch15[61]'(by decide),
  batch17[62]'(by decide), batch20[0]'(by decide), batch29[9]'(by decide), batch32[7]'(by decide), batch33[46]'(by decide), batch36[55]'(by decide),
  batch46[13]'(by decide), batch52[30]'(by decide), batch53[59]'(by decide), batch57[52]'(by decide), batch60[4]'(by decide), batch63[22]'(by decide),
  batch86[40]'(by decide)
]
  ears := #[]
  accepted := localKeys287.contains
  exactCore := true

private def localIndex287 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901592535575, 2, [0, 1, 3, 4, 6], 23⟩, ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17905853948439, 3, [0, 1, 4, 7], 22⟩, ⟨17902633247255, 2, [0, 1, 3, 4, 5], 26⟩, ⟨17902699954711, 2, [0, 6, 7, 8, 9], 23⟩, ⟨17903706726935, 3, [0, 1, 4], 24⟩,
  ⟨17905854333463, 3, [0, 5, 7, 9], 33⟩, ⟨17910149177879, 3, [0, 4, 9], 24⟩, ⟨18452388536855, 2, [0, 1, 7, 8, 9], 18⟩, ⟨19002144473623, 2, [0, 3, 5, 7, 9], 17⟩, ⟨20100582367767, 3, [0, 4, 8, 9], 17⟩, ⟨22299605623319, 3, [4, 5, 7, 8], 16⟩,
  ⟨17901576151575, 2, [0, 1, 4, 5, 9], 26⟩, ⟨17902633116183, 3, [0, 4, 5, 9], 21⟩, ⟨17902649631255, 3, [0, 1, 4, 9], 35⟩, ⟨17904780337687, 3, [0, 4, 9], 24⟩, ⟨17910149046807, 3, [0, 4, 7, 9], 21⟩, ⟨17919812723223, 3, [0, 4, 7, 9], 22⟩,
  ⟨26698725876247, 2, [4, 5, 6, 8, 9], 15⟩
]

private theorem localIndexSound287 : checkSeedIndex localPlan287 localIndex287 = true :=
  index_of_summary_map localPlan287 (by decide +kernel)

private def localTags287 : Array Nat :=
  #[
  3927078284404074068174510350563953649944489787382759442, 393761562356641164443649167710770114410613307398416957482, 393564059318888748752190652820314750151027572240510095364, 324761204488795513639094182088711
]

private theorem localCoverage287 :
    indexedCliqueCoverage localPlan287 localIndex287 17902632854039 34977393566231 localTags287 = true := by decide +kernel

theorem localCovered287 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902632854039 x) (upper : packedSubset x 34977393566231)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan287 localIndex287 localIndexSound287
    localCoverage287 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows287 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8

namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys288 : List Nat := [17902632845879, 17902633370167, 17902649623095, 17904780329527, 17906927813175, 17911222780471, 17919812715063, 26698725868087]

private def localRows288 : List LiftReceipt := [liftRows130[3]'(by decide), liftRows130[10]'(by decide), liftRows130[9]'(by decide), liftRows130[8]'(by decide), liftRows130[7]'(by decide), liftRows130[6]'(by decide), liftRows130[5]'(by decide), liftRows130[4]'(by decide)]

private theorem alignedRows288 :
    localRows288.map (fun row => row.record.core) = localKeys288 := by rfl

private def localPlan288 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[30]'(by decide), batch0[34]'(by decide), batch0[54]'(by decide), batch1[31]'(by decide), batch1[33]'(by decide), batch8[57]'(by decide),
  batch9[16]'(by decide), batch14[22]'(by decide), batch17[56]'(by decide), batch18[23]'(by decide), batch20[20]'(by decide), batch21[50]'(by decide),
  batch22[29]'(by decide), batch29[12]'(by decide), batch30[36]'(by decide), batch33[41]'(by decide), batch37[6]'(by decide), batch37[60]'(by decide),
  batch39[60]'(by decide), batch40[7]'(by decide), batch42[15]'(by decide), batch46[18]'(by decide), batch47[9]'(by decide), batch52[7]'(by decide),
  batch52[28]'(by decide), batch53[59]'(by decide), batch54[2]'(by decide), batch54[5]'(by decide), batch54[32]'(by decide), batch56[34]'(by decide),
  batch57[49]'(by decide), batch58[4]'(by decide), batch59[23]'(by decide), batch59[47]'(by decide), batch60[10]'(by decide), batch61[48]'(by decide),
  batch63[24]'(by decide), batch63[61]'(by decide), batch64[3]'(by decide), batch82[22]'(by decide), batch91[51]'(by decide), batch93[48]'(by decide),
  batch93[49]'(by decide), batch93[52]'(by decide), batch94[2]'(by decide), batch94[4]'(by decide), batch97[63]'(by decide), batch98[0]'(by decide)
]
  ears := #[]
  accepted := localKeys288.contains
  exactCore := true

private def localIndex288 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901592535575, 2, [0, 1, 3, 4, 6], 23⟩, ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17910149431831, 3, [5, 6, 7, 9], 25⟩, ⟨26699799478807, 3, [0, 4, 8], 17⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17901609435671, 2, [0, 4, 5, 8, 9], 24⟩,
  ⟨17901626212919, 3, [0, 8, 9], 26⟩, ⟨17902633247255, 2, [0, 1, 3, 4, 5], 26⟩, ⟨17905854202423, 3, [0, 5, 7, 9], 39⟩, ⟨17905870717495, 3, [1, 5, 6, 9], 34⟩, ⟨17910165684791, 3, [0, 1, 6, 9], 29⟩, ⟨17918755619383, 3, [0, 4, 7], 26⟩,
  ⟨17927328907799, 3, [5, 6, 7, 9], 23⟩, ⟨18452388659735, 2, [0, 1, 7, 8, 9], 18⟩, ⟨19001070731831, 3, [0, 3, 5, 7], 27⟩, ⟨20100582359607, 3, [0, 4, 7, 8], 30⟩, ⟨22299622261303, 3, [1, 4, 8], 21⟩, ⟨22308195549719, 3, [5, 7, 8, 9], 27⟩,
  ⟨26698726261271, 2, [5, 6, 7, 8, 9], 14⟩, ⟨26715905606167, 2, [5, 6, 7, 8, 9], 14⟩, ⟨17901559374391, 2, [0, 1, 4, 5, 9], 28⟩, ⟨17901576536631, 2, [0, 1, 3, 4, 5], 26⟩, ⟨17901593182775, 3, [0, 3, 5, 9], 33⟩, ⟨17902632854071, 3, [0, 1, 4, 9], 22⟩,
  ⟨17902633108023, 3, [0, 1, 5, 9], 16⟩, ⟨17902649631255, 3, [0, 1, 4, 9], 35⟩, ⟨17902649885207, 2, [0, 1, 4, 5, 9], 26⟩, ⟨17902650147351, 3, [0, 1, 5, 9], 37⟩, ⟨17902666400311, 3, [0, 1, 3, 9], 29⟩, ⟨17903707243063, 3, [0, 4, 5, 9], 25⟩,
  ⟨17904780206647, 3, [0, 1, 4, 9], 30⟩, ⟨17904797106711, 3, [0, 4, 9], 24⟩, ⟨17906928206391, 3, [0, 5, 7, 9], 23⟩, ⟨17909075296791, 3, [0, 1, 3, 7], 25⟩, ⟨17910149300791, 3, [0, 4, 7, 9], 24⟩, ⟨17912296522295, 3, [0, 4, 7, 9], 24⟩,
  ⟨17919812977175, 3, [0, 5, 7, 9], 23⟩, ⟨17921960067639, 3, [0, 1, 7, 9], 27⟩, ⟨17923033940535, 3, [0, 7, 9], 17⟩, ⟨22300679225911, 3, [0, 1, 7, 9], 19⟩, ⟨17902633632311, 3, [0, 1, 5, 9], 19⟩, ⟨17904780591671, 3, [0, 4, 5, 9], 24⟩,
  ⟨17904780722743, 3, [0, 4, 5, 9], 29⟩, ⟨17905854079511, 2, [0, 1, 3, 4, 7], 23⟩, ⟨17915517616695, 3, [0, 3, 4, 7], 25⟩, ⟨17919813239351, 3, [0, 5, 7, 9], 23⟩, ⟨26698742645271, 2, [0, 6, 7, 8, 9], 16⟩, ⟨26701946962455, 3, [0, 2, 5, 8], 22⟩
]

private theorem localIndexSound288 : checkSeedIndex localPlan288 localIndex288 = true :=
  index_of_summary_map localPlan288 (by decide +kernel)

private def localTags288 : Array Nat :=
  #[
  3831295851486814617343983044943342565509482891107762189, 3927078284405460739989030643685386778307908054836445225, 3927078284404074089338635443331137376653817956394532906, 3735507572653595835797985007279287503685552738923118634,
  3831295942363738653745913056136603147630579835455733800, 3735507572652208845031376385487418968302535045477433385, 395677232935213928841792894446283230260766366842919387176, 3927078284404074068174510350563953649944507397016260641,
  395294068127884708105468518779673788949133664615618248746, 3927078284404074068174510350563953649944489787650281478, 396347692426589270914369231372366251420203698032611098666, 3735507572652208823695905100241729135252990708032081926,
  396251876379959477702863475446816343719790024605756358696, 3831295851486814617343983044943342565509500513627672577, 1819864853621284261963787709912142647869056132399894568, 392995348200389062959068820006019375260669110882708029464,
  4116
]

private theorem localCoverage288 :
    indexedCliqueCoverage localPlan288 localIndex288 17902632845879 34977393566263 localTags288 = true := by decide +kernel

theorem localCovered288 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902632845879 x) (upper : packedSubset x 34977393566263)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan288 localIndex288 localIndexSound288
    localCoverage288 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows288 kept (equal rfl ▸ correct) noClique

private def localKeys289 : List Nat := [17902632845855, 17902649623071, 26698725868063]

private def localRows289 : List LiftReceipt := [liftRows130[11]'(by decide), liftRows130[13]'(by decide), liftRows130[12]'(by decide)]

private theorem alignedRows289 :
    localRows289.map (fun row => row.record.core) = localKeys289 := by rfl

private def localPlan289 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[30]'(by decide), batch0[34]'(by decide), batch1[31]'(by decide), batch8[18]'(by decide), batch8[57]'(by decide), batch9[15]'(by decide),
  batch14[19]'(by decide), batch17[55]'(by decide), batch18[30]'(by decide), batch19[55]'(by decide), batch21[49]'(by decide), batch29[12]'(by decide),
  batch30[35]'(by decide), batch33[40]'(by decide), batch37[5]'(by decide), batch37[33]'(by decide), batch52[6]'(by decide), batch52[27]'(by decide),
  batch53[59]'(by decide), batch54[2]'(by decide), batch57[48]'(by decide), batch57[51]'(by decide), batch57[53]'(by decide), batch58[4]'(by decide),
  batch59[21]'(by decide), batch63[20]'(by decide), batch82[21]'(by decide), batch91[48]'(by decide), batch92[50]'(by decide), batch97[63]'(by decide)
]
  ears := #[]
  accepted := localKeys289.contains
  exactCore := true

private def localIndex289 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901592535575, 2, [0, 1, 3, 4, 6], 23⟩, ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨26699799478807, 3, [0, 4, 8], 17⟩, ⟨17901592658463, 3, [1, 5, 9], 25⟩, ⟨17901609435671, 2, [0, 4, 5, 8, 9], 24⟩, ⟨17901626212895, 2, [0, 1, 6, 8, 9], 23⟩,
  ⟨17902633239071, 2, [0, 1, 3, 4, 5], 26⟩, ⟨17905854202399, 2, [0, 1, 4, 5, 7], 21⟩, ⟨17905870848535, 2, [0, 1, 5, 6, 9], 21⟩, ⟨17910149038623, 3, [0, 1, 9], 24⟩, ⟨17918755619359, 2, [0, 1, 4, 7, 9], 19⟩, ⟨18452388659735, 2, [0, 1, 7, 8, 9], 18⟩,
  ⟨19001070731807, 3, [1, 5, 9], 19⟩, ⟨20100582359583, 3, [1, 4, 8], 21⟩, ⟨22299622261279, 3, [1, 4, 8], 25⟩, ⟨22301752967711, 3, [1, 4, 7], 19⟩, ⟨17902632854047, 3, [0, 1, 4, 9], 22⟩, ⟨17902633107999, 3, [0, 1, 5, 9], 21⟩,
  ⟨17902649631255, 3, [0, 1, 4, 9], 35⟩, ⟨17902649885207, 2, [0, 1, 4, 5, 9], 26⟩, ⟨17904780206623, 3, [0, 1, 9], 24⟩, ⟨17904780329503, 3, [1, 4, 9], 15⟩, ⟨17904780460575, 2, [0, 1, 4, 7, 9], 23⟩, ⟨17904797106711, 3, [0, 4, 9], 24⟩,
  ⟨17906927813151, 3, [0, 1, 9], 33⟩, ⟨17919812715039, 3, [0, 1, 7, 9], 22⟩, ⟨22300679225887, 2, [0, 1, 2, 7, 9], 16⟩, ⟨17902633116191, 2, [0, 1, 4, 7, 9], 29⟩, ⟨17902666400287, 3, [0, 1, 9], 37⟩, ⟨26698742645271, 2, [0, 6, 7, 8, 9], 16⟩
]

private theorem localIndexSound289 : checkSeedIndex localPlan289 localIndex289 = true :=
  index_of_summary_map localPlan289 (by decide +kernel)

private def localTags289 : Array Nat :=
  #[
  3160818821779622307883271846162057882137265992555626500, 393378453086374166343969003541981209127206817193230008354, 394330321704561077345280677076764076023945654188242440217, 2490341882860152755561624330786312778524234747323813890,
  393665820755227340122028779403638217490895581803200905247, 2298771171308994558063894147631233223248259151632797709, 394144724240565697785143310724082476372584249660987277337, 392803778950807861463590250960901588485676762873281515526,
  1163305415590905253888
]

private theorem localCoverage289 :
    indexedCliqueCoverage localPlan289 localIndex289 17902632845839 34977393566271 localTags289 = true := by decide +kernel

theorem localCovered289 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902632845839 x) (upper : packedSubset x 34977393566271)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan289 localIndex289 localIndexSound289
    localCoverage289 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows289 kept (equal rfl ▸ correct) noClique

private def localKeys290 : List Nat := [17902632846103, 17902632846135, 17902633108247, 17902666400535, 17902666662679, 17904780329751, 17904780591895, 17904813884183, 17904814146327, 17911222780695, 17911223042839, 17911256335127, 17911256597271, 17913370264343, 17913370526487, 17913403818775, 17913404080919]

private def localRows290 : List LiftReceipt := [liftRows130[14]'(by decide), liftRows130[30]'(by decide), liftRows130[22]'(by decide), liftRows130[18]'(by decide), liftRows130[26]'(by decide), liftRows130[16]'(by decide), liftRows130[24]'(by decide), liftRows130[20]'(by decide), liftRows130[28]'(by decide), liftRows130[15]'(by decide), liftRows130[23]'(by decide), liftRows130[19]'(by decide), liftRows130[27]'(by decide), liftRows130[17]'(by decide), liftRows130[25]'(by decide), liftRows130[21]'(by decide), liftRows130[29]'(by decide)]

private theorem alignedRows290 :
    localRows290.map (fun row => row.record.core) = localKeys290 := by rfl

private def localPlan290 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[34]'(by decide), batch0[54]'(by decide), batch1[0]'(by decide), batch1[31]'(by decide), batch1[33]'(by decide), batch7[26]'(by decide),
  batch8[31]'(by decide), batch9[15]'(by decide), batch9[16]'(by decide), batch9[18]'(by decide), batch13[61]'(by decide), batch14[19]'(by decide),
  batch15[20]'(by decide), batch16[4]'(by decide), batch17[58]'(by decide), batch18[2]'(by decide), batch18[38]'(by decide), batch19[16]'(by decide),
  batch21[12]'(by decide), batch21[38]'(by decide), batch28[42]'(by decide), batch29[6]'(by decide), batch29[12]'(by decide), batch30[36]'(by decide),
  batch30[39]'(by decide), batch33[41]'(by decide), batch33[51]'(by decide), batch34[24]'(by decide), batch34[50]'(by decide), batch34[56]'(by decide),
  batch37[20]'(by decide), batch37[60]'(by decide), batch39[8]'(by decide), batch39[37]'(by decide), batch46[2]'(by decide), batch51[63]'(by decide),
  batch52[16]'(by decide), batch52[17]'(by decide), batch52[34]'(by decide), batch53[48]'(by decide), batch53[57]'(by decide), batch54[32]'(by decide),
  batch56[25]'(by decide), batch59[22]'(by decide), batch59[63]'(by decide), batch81[59]'(by decide), batch82[15]'(by decide), batch85[24]'(by decide),
  batch91[49]'(by decide), batch92[50]'(by decide), batch93[51]'(by decide), batch93[55]'(by decide)
]
  ears := #[]
  accepted := localKeys290.contains
  exactCore := true

private def localIndex290 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17910149431831, 3, [5, 6, 7, 9], 25⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨26699799478807, 3, [0, 4, 8], 17⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17901576274711, 3, [0, 5, 8, 9], 30⟩,
  ⟨17901593182743, 3, [0, 3, 5, 9], 17⟩, ⟨17901626212895, 2, [0, 1, 6, 8, 9], 23⟩, ⟨17901626212919, 3, [0, 8, 9], 26⟩, ⟨17901626213143, 3, [0, 8, 9], 26⟩, ⟨17902632723223, 2, [0, 1, 3, 4, 9], 28⟩, ⟨17902633239071, 2, [0, 1, 3, 4, 5], 26⟩,
  ⟨17903706456887, 3, [0, 3, 4, 9], 29⟩, ⟨17903706981143, 3, [0, 5, 7, 9], 25⟩, ⟨17905854202647, 3, [0, 5, 7, 9], 37⟩, ⟨17905854464791, 3, [0, 3, 5, 9], 27⟩, ⟨17905887494935, 3, [0, 3, 5, 9], 27⟩, ⟨17908001424151, 3, [0, 3, 7, 9], 33⟩,
  ⟨17914443875095, 3, [0, 3, 7, 9], 27⟩, ⟨17918738973463, 3, [0, 5, 7, 9], 27⟩, ⟨18451348472343, 3, [5, 8, 9], 23⟩, ⟨18452388528919, 3, [0, 7, 9], 19⟩, ⟨18452388659735, 2, [0, 1, 7, 8, 9], 18⟩, ⟨19001070731831, 3, [0, 3, 5, 7], 27⟩,
  ⟨19001070732055, 3, [0, 3, 5, 9], 33⟩, ⟨20100582359607, 3, [0, 4, 7, 8], 30⟩, ⟨20100582490903, 3, [4, 7, 8], 18⟩, ⟨20100615782935, 3, [0, 2, 8, 9], 18⟩, ⟨20101655970583, 3, [0, 8, 9], 17⟩, ⟨20101656101399, 3, [7, 8, 9], 25⟩,
  ⟨22299639562775, 3, [0, 2, 5, 7], 25⟩, ⟨22308195549719, 3, [5, 7, 8, 9], 27⟩, ⟨26697652257559, 3, [5, 8, 9], 16⟩, ⟨26697685680663, 3, [5, 8, 9], 18⟩, ⟨17901575881503, 3, [1, 8, 9], 32⟩, ⟨17902632846111, 3, [1, 5, 9], 23⟩,
  ⟨17902632977183, 3, [0, 1, 9], 33⟩, ⟨17902632977207, 3, [0, 1, 5, 9], 32⟩, ⟨17902633370391, 3, [0, 5, 7, 9], 17⟩, ⟨17902649492279, 3, [0, 4, 8, 9], 28⟩, ⟨17902649623319, 3, [0, 8, 9], 32⟩, ⟨17902666400311, 3, [0, 1, 3, 9], 29⟩,
  ⟨17903706587935, 3, [1, 5, 9], 25⟩, ⟨17906927813399, 3, [0, 3, 7, 9], 17⟩, ⟨17910149038903, 3, [0, 1, 3, 9], 36⟩, ⟨22299639169559, 3, [3, 5, 8, 9], 33⟩, ⟨22300679226135, 3, [5, 7, 8, 9], 29⟩, ⟨26697652126487, 3, [0, 5, 8], 23⟩,
  ⟨17902633370423, 3, [0, 5, 7, 9], 29⟩, ⟨17902666400287, 3, [0, 1, 9], 37⟩, ⟨17904814277143, 3, [0, 5, 7, 9], 27⟩, ⟨17906927813431, 3, [0, 3, 7, 9], 29⟩
]

private theorem localIndexSound290 : checkSeedIndex localPlan290 localIndex290 = true :=
  index_of_summary_map localPlan290 (by decide +kernel)

private def localTags290 : Array Nat :=
  #[
  3065036388862362857052744223633632370134420816694345731, 394623629098089830073313067346962711231965518665422602273, 395102538338177307239324841801447324081807062125128126485, 394432061309095930612870958857830307239595444798364192792,
  392606270067115802788725299406132050228591856319397498899, 4501768496800599000376152045404252741688305620019384366, 3160818821779622329068166997892511223366369750628110339, 394240499366443093716969948187322722877984698101204975650,
  394623630559256941594096248603170579249050693332732350466, 4501768496800599000376152045404177440928889948428439572, 4118643150060188369397556852765570698264286937362534403, 2394559450879526304444871248423800557687240837870911535,
  394432061309095928911459124253137989922722390102903816218, 3831295851486814617343983044943417829375146481214885907, 393186892605312160571949333548340461198259052975097511977, 3927078284404074068174510350563953649944489787382763525,
  3831295851488203671181803248632862681251093357854916650, 3070997945230175523843595729298278818181400312670715945, 394623630559591452431791841029355151559765811323553841185, 395102538338177307239324841801447324081807062125128126486,
  3831295851486814617343983044943417663354731309986877464, 3735507663306127790141019899032278875472427034465665065, 393665781385426251752881501937750085447520037465070567464, 395102558799846951482723084724139517939676139791589638176,
  395294060729856413761461568027864603091415018181517119512, 3065036388862362857053070410908778666263315760085995549, 394144715472068793321471076150976080165882824685642711073, 3927078284404074068174510350563953651090391962781356033,
  397113913889970428009991915866427246207039182954925064234, 3160818821779622307883271846162057882137283606482325504, 394432059847505091343319821192706558423282758492910714914, 4310149646260127931450952481636452796812512754555162643,
  397018122689069190401271098659040005818756267096754946053, 1163300630645149732898
]

private theorem localCoverage290 :
    indexedCliqueCoverage localPlan290 localIndex290 17902632846087 34977393566527 localTags290 = true := by decide +kernel

theorem localCovered290 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902632846087 x) (upper : packedSubset x 34977393566527)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan290 localIndex290 localIndexSound290
    localCoverage290 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows290 kept (equal rfl ▸ correct) noClique

private def localKeys291 : List Nat := [17902632845975, 17902633370263, 17906927813271, 17906928337559, 17911222780567, 17915517747863, 17919812715159, 17919813239447, 17924107682455, 17924108206743]

private def localRows291 : List LiftReceipt := [liftRows130[31]'(by decide), liftRows131[5]'(by decide), liftRows131[2]'(by decide), liftRows131[7]'(by decide), liftRows131[1]'(by decide), liftRows131[4]'(by decide), liftRows131[0]'(by decide), liftRows131[6]'(by decide), liftRows131[3]'(by decide), liftRows131[8]'(by decide)]

private theorem alignedRows291 :
    localRows291.map (fun row => row.record.core) = localKeys291 := by rfl

private def localPlan291 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[54]'(by decide), batch1[33]'(by decide), batch1[50]'(by decide), batch3[18]'(by decide), batch7[14]'(by decide), batch7[25]'(by decide),
  batch8[19]'(by decide), batch9[17]'(by decide), batch14[11]'(by decide), batch15[54]'(by decide), batch22[29]'(by decide), batch27[56]'(by decide),
  batch32[1]'(by decide), batch33[43]'(by decide), batch37[60]'(by decide), batch39[60]'(by decide), batch39[63]'(by decide), batch51[60]'(by decide),
  batch51[61]'(by decide), batch52[0]'(by decide), batch52[8]'(by decide), batch82[23]'(by decide), batch86[39]'(by decide), batch98[0]'(by decide)
]
  ears := #[]
  accepted := localKeys291.contains
  exactCore := true

private def localIndex291 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17910149431831, 3, [5, 6, 7, 9], 25⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17901558981527, 2, [0, 3, 4, 5, 6], 28⟩, ⟨17901559366295, 3, [3, 4, 5, 7], 29⟩, ⟨17901575881367, 3, [0, 5, 9], 26⟩, ⟨17901576274583, 2, [0, 1, 3, 5, 6], 25⟩,
  ⟨17901592658583, 3, [0, 3, 5, 9], 35⟩, ⟨17901626213015, 2, [3, 4, 5, 6, 9], 23⟩, ⟨17902632845967, 3, [1, 3, 5, 9], 35⟩, ⟨17903706587799, 3, [3, 4, 5, 9], 29⟩, ⟨17927328907799, 3, [5, 6, 7, 9], 23⟩, ⟨18451314918039, 2, [0, 2, 3, 4, 5], 18⟩,
  ⟨19002144342679, 3, [0, 3, 5, 9], 33⟩, ⟨20100582359703, 3, [3, 7, 8], 23⟩, ⟨22308195549719, 3, [5, 7, 8, 9], 27⟩, ⟨26698726261271, 2, [5, 6, 7, 8, 9], 14⟩, ⟨26714831864471, 2, [0, 2, 7, 8, 9], 14⟩, ⟨17902632845983, 3, [0, 1, 9], 33⟩,
  ⟨17902632846007, 3, [0, 3, 5, 9], 41⟩, ⟨17902632846231, 3, [0, 3, 5, 9], 29⟩, ⟨17902632854167, 3, [3, 4, 9], 33⟩, ⟨22300679226007, 3, [5, 7, 8, 9], 25⟩, ⟨26698725868183, 3, [7, 8, 9], 15⟩, ⟨26701946962455, 3, [0, 2, 5, 8], 22⟩
]

private theorem localIndexSound291 : checkSeedIndex localPlan291 localIndex291 = true :=
  index_of_summary_map localPlan291 (by decide +kernel)

private def localTags291 : Array Nat :=
  #[
  2969248110027757063383897408405693854028420031537414152, 393570028182696458485510863953996330664265796950459220000, 393474235519358324287283893893696728278577130062599622668, 393474235519202213966658675717629026300049480055267659787,
  394336278785346342512143047005907481461030662233827971083, 393570028182562654014319680215147116354629924275092197389, 393570017951716681520021293442230251566559043767572828172, 3065036388862362857053067558702181578539611933471608844,
  393474235519358323947001526972758264815202522630564479009, 393378453086374164663658663370374431292681717116339425291, 393570028182540353269121149592005580636357258419917361152, 393474235519358323947001526972758264815202522630831411212,
  393953132976647763601142344453710030280220374174250569739, 6011247756601680963150770330398023060350024278081539
]

private theorem localCoverage291 :
    indexedCliqueCoverage localPlan291 localIndex291 17902632845959 34977393566655 localTags291 = true := by decide +kernel

theorem localCovered291 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902632845959 x) (upper : packedSubset x 34977393566655)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan291 localIndex291 localIndexSound291
    localCoverage291 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows291 kept (equal rfl ▸ correct) noClique

private def localKeys292 : List Nat := []

private def localRows292 : List LiftReceipt := []

private theorem alignedRows292 :
    localRows292.map (fun row => row.record.core) = localKeys292 := by rfl

private def localPlan292 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch51[60]'(by decide), batch51[62]'(by decide)
]
  ears := #[]
  accepted := localKeys292.contains
  exactCore := true

private def localIndex292 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17902632845983, 3, [0, 1, 9], 33⟩, ⟨17902632845911, 3, [0, 3, 5, 9], 35⟩
]

private theorem localIndexSound292 : checkSeedIndex localPlan292 localIndex292 = true :=
  index_of_summary_map localPlan292 (by decide +kernel)

private def localTags292 : Array Nat :=
  #[
  103857960118140016230076855851665714755160324767751
]

private theorem localCoverage292 :
    indexedCliqueCoverage localPlan292 localIndex292 17902632845895 34977393566719 localTags292 = true := by decide +kernel

theorem localCovered292 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902632845895 x) (upper : packedSubset x 34977393566719)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan292 localIndex292 localIndexSound292
    localCoverage292 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows292 kept (equal rfl ▸ correct) noClique

private def localKeys293 : List Nat := [17902632849943, 17902632849975, 17902632850199, 17902649627167, 17902649627191, 17904780333591, 17904780333847, 17906927817239, 17906927817271, 17919812719127, 17919812719159, 17921960202775, 26698725872151]

private def localRows293 : List LiftReceipt := [liftRows131[9]'(by decide), liftRows131[15]'(by decide), liftRows131[20]'(by decide), liftRows131[19]'(by decide), liftRows131[18]'(by decide), liftRows131[13]'(by decide), liftRows131[21]'(by decide), liftRows131[12]'(by decide), liftRows131[17]'(by decide), liftRows131[11]'(by decide), liftRows131[16]'(by decide), liftRows131[14]'(by decide), liftRows131[10]'(by decide)]

private theorem alignedRows293 :
    localRows293.map (fun row => row.record.core) = localKeys293 := by rfl

private def localPlan293 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[30]'(by decide), batch1[31]'(by decide), batch3[2]'(by decide), batch3[9]'(by decide), batch3[28]'(by decide), batch3[30]'(by decide),
  batch6[57]'(by decide), batch8[19]'(by decide), batch8[21]'(by decide), batch9[15]'(by decide), batch9[16]'(by decide), batch9[17]'(by decide),
  batch9[18]'(by decide), batch9[60]'(by decide), batch13[61]'(by decide), batch14[19]'(by decide), batch14[21]'(by decide), batch14[60]'(by decide),
  batch15[54]'(by decide), batch17[42]'(by decide), batch17[43]'(by decide), batch18[23]'(by decide), batch18[27]'(by decide), batch19[18]'(by decide),
  batch19[55]'(by decide), batch19[58]'(by decide), batch21[38]'(by decide), batch21[49]'(by decide), batch21[50]'(by decide), batch21[54]'(by decide),
  batch22[23]'(by decide), batch27[34]'(by decide), batch27[56]'(by decide), batch27[58]'(by decide), batch30[35]'(by decide), batch30[36]'(by decide),
  batch30[39]'(by decide), batch30[41]'(by decide), batch31[14]'(by decide), batch32[7]'(by decide), batch33[40]'(by decide), batch33[41]'(by decide),
  batch34[20]'(by decide), batch34[54]'(by decide), batch34[56]'(by decide), batch36[43]'(by decide), batch36[48]'(by decide), batch37[5]'(by decide),
  batch37[6]'(by decide), batch37[13]'(by decide), batch37[48]'(by decide), batch38[2]'(by decide), batch38[61]'(by decide), batch40[7]'(by decide),
  batch42[14]'(by decide), batch46[4]'(by decide), batch51[31]'(by decide), batch51[32]'(by decide), batch51[38]'(by decide), batch51[40]'(by decide),
  batch52[2]'(by decide), batch52[3]'(by decide), batch52[4]'(by decide), batch52[10]'(by decide), batch52[20]'(by decide), batch52[29]'(by decide),
  batch53[58]'(by decide), batch53[59]'(by decide), batch56[27]'(by decide), batch57[46]'(by decide), batch57[47]'(by decide), batch58[2]'(by decide),
  batch58[38]'(by decide), batch62[23]'(by decide), batch63[15]'(by decide), batch82[15]'(by decide), batch82[18]'(by decide), batch85[24]'(by decide),
  batch85[29]'(by decide), batch91[39]'(by decide), batch91[40]'(by decide), batch91[41]'(by decide), batch91[44]'(by decide), batch93[41]'(by decide),
  batch93[52]'(by decide), batch94[3]'(by decide), batch97[57]'(by decide), batch97[62]'(by decide), batch98[0]'(by decide)
]
  ears := #[]
  accepted := localKeys293.contains
  exactCore := true

private def localIndex293 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901592535575, 2, [0, 1, 3, 4, 6], 23⟩, ⟨26699799478807, 3, [0, 4, 8], 17⟩, ⟨17901559239319, 2, [0, 3, 4, 5, 9], 27⟩, ⟨17901559247383, 3, [0, 1, 4, 9], 33⟩, ⟨17901559501367, 2, [0, 3, 4, 5, 9], 26⟩, ⟨17901559501463, 3, [0, 3, 5, 9], 33⟩,
  ⟨17901575754391, 3, [0, 8, 9], 28⟩, ⟨17901592658583, 3, [0, 3, 5, 9], 35⟩, ⟨17901592662551, 3, [0, 5, 8, 9], 28⟩, ⟨17901626212895, 2, [0, 1, 6, 8, 9], 23⟩, ⟨17901626212919, 3, [0, 8, 9], 26⟩, ⟨17901626213015, 2, [3, 4, 5, 6, 9], 23⟩,
  ⟨17901626213143, 3, [0, 8, 9], 26⟩, ⟨17901642990103, 2, [0, 4, 6, 8, 9], 23⟩, ⟨17902632723223, 2, [0, 1, 3, 4, 9], 28⟩, ⟨17902633239071, 2, [0, 1, 3, 4, 5], 26⟩, ⟨17902633243159, 3, [0, 5, 7, 9], 29⟩, ⟨17902699954711, 2, [0, 6, 7, 8, 9], 23⟩,
  ⟨17903706587799, 3, [3, 4, 5, 9], 29⟩, ⟨17905853944471, 3, [0, 3, 7, 9], 31⟩, ⟨17905853944599, 3, [0, 3, 7, 9], 29⟩, ⟨17905870717495, 3, [1, 5, 6, 9], 34⟩, ⟨17905870721559, 2, [0, 1, 5, 6, 9], 21⟩, ⟨17908001427991, 3, [0, 7, 9], 23⟩,
  ⟨17910149038623, 3, [0, 1, 9], 24⟩, ⟨17910149042711, 3, [0, 6, 7, 9], 28⟩, ⟨17918738973463, 3, [0, 5, 7, 9], 27⟩, ⟨17918755619359, 2, [0, 1, 4, 7, 9], 19⟩, ⟨17918755619383, 3, [0, 4, 7], 26⟩, ⟨17918755623447, 2, [0, 1, 5, 6, 7], 19⟩,
  ⟨17923033813527, 3, [0, 7, 9], 17⟩, ⟨18451314790967, 3, [1, 4, 9], 21⟩, ⟨18451314918039, 2, [0, 2, 3, 4, 5], 18⟩, ⟨18451314922007, 2, [0, 1, 4, 6, 7], 18⟩, ⟨19001070731807, 3, [1, 5, 9], 19⟩, ⟨19001070731831, 3, [0, 3, 5, 7], 27⟩,
  ⟨19001070732055, 3, [0, 3, 5, 9], 33⟩, ⟨19001070735895, 3, [0, 5, 9], 19⟩, ⟨19001087382039, 3, [0, 8, 9], 26⟩, ⟨19002144473623, 2, [0, 3, 5, 7, 9], 17⟩, ⟨20100582359583, 3, [1, 4, 8], 21⟩, ⟨20100582359607, 3, [0, 4, 7, 8], 30⟩,
  ⟨20100599136791, 2, [0, 1, 4, 8, 9], 16⟩, ⟨20101655978519, 3, [4, 6, 7, 9], 22⟩, ⟨20101656101399, 3, [7, 8, 9], 25⟩, ⟨22299605488159, 3, [1, 4, 9], 17⟩, ⟨22299605496343, 3, [0, 4, 7, 8], 20⟩, ⟨22299622261279, 3, [1, 4, 8], 25⟩,
  ⟨22299622261303, 3, [1, 4, 8], 21⟩, ⟨22299622392343, 2, [0, 4, 5, 8, 9], 15⟩, ⟨22303900455447, 2, [0, 5, 7, 8, 9], 15⟩, ⟨22318932836887, 3, [0, 1, 5, 7], 21⟩, ⟨26697651999287, 3, [0, 8, 9], 24⟩, ⟨26715905606167, 2, [5, 6, 7, 8, 9], 14⟩,
  ⟨17901559370271, 3, [1, 4, 5, 9], 32⟩, ⟨17901575885591, 3, [0, 4, 8, 9], 31⟩, ⟨17902632719031, 3, [0, 1, 3, 9], 31⟩, ⟨17902632718935, 3, [0, 2, 3, 9], 33⟩, ⟨17902632727071, 3, [0, 1, 4, 9], 40⟩, ⟨17902632727191, 3, [0, 3, 4, 9], 40⟩,
  ⟨17902632849951, 3, [1, 7, 9], 15⟩, ⟨17902632850063, 3, [0, 1, 5, 9], 39⟩, ⟨17902632850071, 3, [3, 4, 5, 9], 19⟩, ⟨17902632858135, 3, [0, 4, 9], 15⟩, ⟨17902632981271, 3, [0, 4, 7, 9], 33⟩, ⟨17902633112087, 3, [0, 4, 7, 9], 29⟩,
  ⟨17902649627159, 3, [0, 7, 9], 15⟩, ⟨17902649631255, 3, [0, 1, 4, 9], 35⟩, ⟨17903706599959, 3, [0, 4, 9], 24⟩, ⟨17904780202527, 3, [1, 4, 9], 24⟩, ⟨17904780202551, 3, [0, 1, 7, 9], 25⟩, ⟨17904796979735, 3, [0, 4, 9], 24⟩,
  ⟨17905854075423, 3, [0, 1, 9], 33⟩, ⟨17918738985495, 3, [0, 4, 7, 9], 22⟩, ⟨17919812588063, 3, [0, 1, 9], 24⟩, ⟨22300679226135, 3, [5, 7, 8, 9], 29⟩, ⟨22300679229975, 3, [0, 7, 9], 19⟩, ⟨26697652126487, 3, [0, 5, 8], 23⟩,
  ⟨26697652138519, 3, [4, 8, 9], 17⟩, ⟨17902632850207, 3, [1, 4, 5, 9], 34⟩, ⟨17902632850231, 3, [0, 4, 5, 9], 34⟩, ⟨17902632850327, 3, [0, 3, 5, 9], 41⟩, ⟨17902632858167, 3, [0, 1, 4, 9], 40⟩, ⟨17903723368983, 3, [1, 4, 9], 28⟩,
  ⟨17905854079511, 2, [0, 1, 3, 4, 7], 23⟩, ⟨17919812719255, 3, [3, 4, 5, 9], 25⟩, ⟨26697668907543, 3, [5, 8, 9], 25⟩, ⟨26697652130335, 3, [1, 6, 8], 19⟩, ⟨26701946962455, 3, [0, 2, 5, 8], 22⟩
]

private theorem localIndexSound293 : checkSeedIndex localPlan293 localIndex293 = true :=
  index_of_summary_map localPlan293 (by decide +kernel)

private def localTags293 : Array Nat :=
  #[
  2394559359065967566777140790297240270102682377398976518, 4501774342829449409473914780316249477146173626132660250, 399604276052121955389837411022281650769363325283308671052, 4501768496800599000376152045404177442079841201215049772,
  396539280676850005004930814854224434803506751905259982936, 4501768496800599000376152045404177440928889987085176871, 392414708124507566681430506027738337121210560817981558785, 3065036388862362878237639771510943059362023219500159027,
  395868802186133202931344282517005493389448646703471263777, 2298771080232771924546325491873122226351759131248758817, 398353122499334035598471338023033637630944826821585797145, 398742169941474346671501818561617536035652973692506214478,
  3256601254607680139049144342970379946981235082936913936, 3741489590243654913536444738373129241599396821875556391, 3166794993319917583564502879270829582078400571940339752, 395294106127618615081313328978007699418467991113144139810,
  394719417376656824563880566734074728044762534179898916903, 3927078284404074068174510350563953649944507311117176902, 399029543547099477131423668112924047189530746825237790762, 2298771080231360411963252649049853392567326920145375242,
  398065779585421681437529147955442954659016313236176371737, 2400522376868533704429478588624291349726212646817828951, 400556090685357601241459224609474279118614065515457347610, 397497039236844645154177818179084974918388118796680826927,
  2490341791983227017628437837893518433516408450907574330, 399508530156857133277860051221520741635026968191287951391, 3927078284404074068174510355502491163640452417365217324, 393474245749958992008417392766891276200908560227925426218,
  383128269901210848002134951654588120261968925788934152, 3256601254607680139049144342970379946981235082668605486, 392516414113969530884148367525104942233214037773558612007, 287354606928988745660691162027407463513612112920842299,
  1310888938548566556676
]

private theorem localCoverage293 :
    indexedCliqueCoverage localPlan293 localIndex293 17902632849927 34977393570815 localTags293 = true := by decide +kernel

theorem localCovered293 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902632849927 x) (upper : packedSubset x 34977393570815)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan293 localIndex293 localIndexSound293
    localCoverage293 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows293 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8

namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys294 : List Nat := [17902632847895, 17902632848023, 17902632848151, 17902633110039, 17902633110295, 17902666402327, 17902666402583, 17902666664471, 17902666664727, 17911222782487, 17911222782743]

private def localRows294 : List LiftReceipt := [liftRows131[22]'(by decide), liftRows132[0]'(by decide), liftRows131[27]'(by decide), liftRows131[25]'(by decide), liftRows131[30]'(by decide), liftRows131[24]'(by decide), liftRows131[29]'(by decide), liftRows131[26]'(by decide), liftRows131[31]'(by decide), liftRows131[23]'(by decide), liftRows131[28]'(by decide)]

private theorem alignedRows294 :
    localRows294.map (fun row => row.record.core) = localKeys294 := by rfl

private def localPlan294 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[34]'(by decide), batch1[0]'(by decide), batch1[33]'(by decide), batch1[56]'(by decide), batch3[18]'(by decide), batch3[25]'(by decide),
  batch3[31]'(by decide), batch3[51]'(by decide), batch6[55]'(by decide), batch6[59]'(by decide), batch7[17]'(by decide), batch8[19]'(by decide),
  batch8[21]'(by decide), batch9[17]'(by decide), batch9[18]'(by decide), batch9[20]'(by decide), batch13[54]'(by decide), batch14[12]'(by decide),
  batch15[26]'(by decide), batch15[28]'(by decide), batch15[56]'(by decide), batch17[58]'(by decide), batch17[59]'(by decide), batch18[38]'(by decide),
  batch18[39]'(by decide), batch19[10]'(by decide), batch21[38]'(by decide), batch22[29]'(by decide), batch27[32]'(by decide), batch28[38]'(by decide),
  batch28[42]'(by decide), batch29[7]'(by decide), batch29[12]'(by decide), batch30[39]'(by decide), batch30[40]'(by decide), batch30[48]'(by decide),
  batch33[43]'(by decide), batch33[45]'(by decide), batch34[52]'(by decide), batch37[60]'(by decide), batch39[34]'(by decide), batch39[59]'(by decide),
  batch41[37]'(by decide), batch51[32]'(by decide), batch51[62]'(by decide), batch52[1]'(by decide), batch52[5]'(by decide), batch52[8]'(by decide),
  batch52[9]'(by decide), batch52[29]'(by decide), batch60[3]'(by decide), batch60[7]'(by decide), batch60[11]'(by decide), batch60[36]'(by decide),
  batch62[18]'(by decide), batch62[31]'(by decide), batch63[21]'(by decide), batch81[8]'(by decide), batch81[15]'(by decide), batch81[22]'(by decide),
  batch81[56]'(by decide), batch81[59]'(by decide), batch82[15]'(by decide), batch82[17]'(by decide), batch91[37]'(by decide), batch91[42]'(by decide),
  batch91[43]'(by decide)
]
  ears := #[]
  accepted := localKeys294.contains
  exactCore := true

private def localIndex294 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17901558983447, 3, [0, 1, 4, 9], 38⟩, ⟨17901559366295, 3, [3, 4, 5, 7], 29⟩, ⟨17901559499543, 3, [0, 3, 4, 5], 37⟩,
  ⟨17901559503383, 2, [0, 3, 4, 5, 9], 26⟩, ⟨17901559630359, 3, [0, 3, 5, 7], 33⟩, ⟨17901575752471, 3, [0, 6, 8, 9], 30⟩, ⟨17901575756311, 3, [0, 3, 4, 6], 29⟩, ⟨17901575883287, 2, [0, 4, 6, 8, 9], 25⟩, ⟨17901592658583, 3, [0, 3, 5, 9], 35⟩,
  ⟨17901592662551, 3, [0, 5, 8, 9], 28⟩, ⟨17901626213015, 2, [3, 4, 5, 6, 9], 23⟩, ⟨17901626213143, 3, [0, 8, 9], 26⟩, ⟨17901626214935, 3, [3, 4, 6, 9], 25⟩, ⟨17902632716887, 3, [0, 2, 3, 9], 31⟩, ⟨17902632847887, 3, [1, 4, 7, 9], 42⟩,
  ⟨17903706458775, 3, [0, 3, 4, 9], 27⟩, ⟨17903706458903, 3, [0, 4, 7, 9], 32⟩, ⟨17903706589719, 3, [0, 4, 7, 9], 36⟩, ⟨17905854202647, 3, [0, 5, 7, 9], 37⟩, ⟨17905854204439, 3, [0, 4, 5, 7], 35⟩, ⟨17905887494935, 3, [0, 3, 5, 9], 27⟩,
  ⟨17905887496727, 3, [0, 3, 9], 23⟩, ⟨17906927684119, 3, [0, 3, 7, 9], 35⟩, ⟨17918738973463, 3, [0, 5, 7, 9], 27⟩, ⟨17927328907799, 3, [5, 6, 7, 9], 23⟩, ⟨18451314789015, 2, [0, 2, 3, 5, 6], 18⟩, ⟨18451348343319, 3, [6, 7, 8], 20⟩,
  ⟨18451348472343, 3, [5, 8, 9], 23⟩, ⟨18452388530711, 3, [6, 7, 9], 19⟩, ⟨18452388659735, 2, [0, 1, 7, 8, 9], 18⟩, ⟨19001070732055, 3, [0, 3, 5, 9], 33⟩, ⟨19001070733847, 3, [0, 3, 8], 19⟩, ⟨19001070993943, 3, [0, 5, 7], 21⟩,
  ⟨20100582359703, 3, [3, 7, 8], 23⟩, ⟨20100582361623, 3, [4, 7, 8], 18⟩, ⟨20101655972375, 3, [0, 2, 6, 9], 26⟩, ⟨22308195549719, 3, [5, 7, 8, 9], 27⟩, ⟨26697685551639, 3, [0, 3, 6, 8], 20⟩, ⟨26698725739031, 3, [6, 8, 9], 19⟩,
  ⟨17901559106231, 3, [0, 4, 5, 9], 31⟩, ⟨17902632718935, 3, [0, 2, 3, 9], 33⟩, ⟨17902632845911, 3, [0, 3, 5, 9], 35⟩, ⟨17902632847927, 3, [0, 3, 4, 9], 36⟩, ⟨17902632851991, 3, [0, 3, 4, 9], 24⟩, ⟨17902632854167, 3, [3, 4, 9], 33⟩,
  ⟨17902632856087, 3, [0, 3, 4, 9], 39⟩, ⟨17902633112087, 3, [0, 4, 7, 9], 29⟩, ⟨17910149040791, 3, [3, 6, 7, 9], 35⟩, ⟨17910149171991, 3, [0, 4, 7, 9], 36⟩, ⟨17910149302807, 3, [0, 4, 7, 9], 36⟩, ⟨17910182595095, 3, [0, 6, 7, 9], 36⟩,
  ⟨17918738975383, 3, [0, 3, 7, 9], 23⟩, ⟨17918739237399, 3, [0, 5, 7, 9], 21⟩, ⟨17919812717079, 3, [0, 3, 7, 9], 27⟩, ⟨22299605617303, 3, [3, 5, 8, 9], 17⟩, ⟨22299605748503, 3, [0, 4, 5, 7], 27⟩, ⟨22299605879319, 3, [0, 4, 5, 7], 20⟩,
  ⟨22299639040791, 3, [0, 3, 9], 25⟩, ⟨22299639169559, 3, [3, 5, 8, 9], 33⟩, ⟨22300679226135, 3, [5, 7, 8, 9], 29⟩, ⟨22300679227927, 3, [5, 7, 8, 9], 25⟩, ⟨17902632848279, 3, [0, 3, 5, 9], 41⟩, ⟨17902632852119, 3, [0, 3, 4, 9], 35⟩,
  ⟨17902632852247, 3, [0, 4, 5, 9], 36⟩
]

private theorem localIndexSound294 : checkSeedIndex localPlan294 localIndex294 = true :=
  index_of_summary_map localPlan294 (by decide +kernel)

private def localTags294 : Array Nat :=
  #[
  2298771080231360411963252728277938890506173618462261260, 4501768496800599000376152045404177440928872420400037913, 4118643150060188369397556852830852895440476507729760297, 2969248201149994401324590995204920673985062459282685999,
  395868829954462198422738663858662746019922362378143989792, 2394559359067357641498409181659225222116682662902829090, 396245946976672288827326373595614034539686361734315966490, 3065036388863748167815682870473992362423796832460410939,
  395677234397741409278067942619247596052455775048449523745, 293354162495492183192911947755164049728466467940274206, 3160818821779622307883271846162057882137265992555692036, 395389884175830259575692054553086463893368983271988723746,
  395485672454687145336072593782361481430815383020864933914, 3831295851486814617343983044943417921610555742574219296, 394527884663323105994699789956489257211807454072320688169, 3256601254607680139049144342970379948130514983558451219,
  394815196886414702775422420708915610371699024738810069031, 3927078284404074068174510350563953651090391988551618611, 394144714011169266582939133844905365381568486081125089322, 1245159935487556992208201855621579569341832980410667008,
  3927078284404074068174510350563953649944489787382759442, 394048938885849415142659941642553504752227523775731269674, 398448907854295624417701932514263111318549405513728856077, 396533288428213263344753996665439954826174277530203656209,
  287354606081560066618430532084223182950959526378475537, 393474238442917727185187524888792415622329476873620160516, 772259019483003602175846577624110568379400760034988041, 396437507456909145269791896140418247676714788628405157891,
  393953184130140302899198481595986756947612666840314220561, 102
]

private theorem localCoverage294 :
    indexedCliqueCoverage localPlan294 localIndex294 17902632847879 34977393572863 localTags294 = true := by decide +kernel

theorem localCovered294 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902632847879 x) (upper : packedSubset x 34977393572863)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan294 localIndex294 localIndexSound294
    localCoverage294 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows294 kept (equal rfl ▸ correct) noClique

private def localKeys295 : List Nat := []

private def localRows295 : List LiftReceipt := []

private theorem alignedRows295 :
    localRows295.map (fun row => row.record.core) = localKeys295 := by rfl

private def localPlan295 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch13[57]'(by decide), batch14[12]'(by decide), batch41[3]'(by decide), batch91[38]'(by decide)
]
  ears := #[]
  accepted := localKeys295.contains
  exactCore := true

private def localIndex295 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17902632717847, 3, [0, 3, 4, 6], 31⟩, ⟨17902632847887, 3, [1, 4, 7, 9], 42⟩, ⟨17901558976407, 3, [0, 2, 4, 9], 37⟩, ⟨17902632846871, 3, [0, 4, 7, 9], 42⟩
]

private theorem localIndexSound295 : checkSeedIndex localPlan295 localIndex295 = true :=
  index_of_summary_map localPlan295 (by decide +kernel)

private def localTags295 : Array Nat :=
  #[
  293330777464366856389150740378241332452623747587571723, 383128361088932103339159277884528634465713923422027780, 6892969823227244690165135966254
]

private theorem localCoverage295 :
    indexedCliqueCoverage localPlan295 localIndex295 17902632846855 34977393573887 localTags295 = true := by decide +kernel

theorem localCovered295 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902632846855 x) (upper : packedSubset x 34977393573887)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan295 localIndex295 localIndexSound295
    localCoverage295 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows295 kept (equal rfl ▸ correct) noClique

private def localKeys296 : List Nat := [17902632780303, 17902632780311, 17902632780343, 17902632780567, 17902632788503, 17902633042455, 17902633304599, 17902633304855, 17902666334743, 17906927747607, 17906927747863, 17906928009751, 17906928271895, 17906961302039, 17919812649495, 17919812649751, 17919812657687, 17919812911639, 17919813173783, 17919813174039, 17924107616791, 17924107617047, 17924107878935, 17924108141079, 26698725802519]

private def localRows296 : List LiftReceipt := [liftRows132[19]'(by decide), liftRows132[1]'(by decide), liftRows132[18]'(by decide), liftRows132[20]'(by decide), liftRows132[16]'(by decide), liftRows132[12]'(by decide), liftRows132[8]'(by decide), liftRows132[24]'(by decide), liftRows132[6]'(by decide), liftRows132[4]'(by decide), liftRows132[22]'(by decide), liftRows132[14]'(by decide), liftRows132[10]'(by decide), liftRows132[7]'(by decide), liftRows132[3]'(by decide), liftRows132[21]'(by decide), liftRows132[17]'(by decide), liftRows132[13]'(by decide), liftRows132[9]'(by decide), liftRows132[25]'(by decide), liftRows132[5]'(by decide), liftRows132[23]'(by decide), liftRows132[15]'(by decide), liftRows132[11]'(by decide), liftRows132[2]'(by decide)]

private theorem alignedRows296 :
    localRows296.map (fun row => row.record.core) = localKeys296 := by rfl

private def localPlan296 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[30]'(by decide), batch0[33]'(by decide), batch0[34]'(by decide), batch0[51]'(by decide), batch0[54]'(by decide), batch0[59]'(by decide),
  batch1[0]'(by decide), batch1[18]'(by decide), batch1[26]'(by decide), batch1[29]'(by decide), batch1[32]'(by decide), batch2[34]'(by decide),
  batch7[7]'(by decide), batch8[8]'(by decide), batch8[26]'(by decide), batch8[56]'(by decide), batch9[7]'(by decide), batch9[13]'(by decide),
  batch9[28]'(by decide), batch9[59]'(by decide), batch10[3]'(by decide), batch13[63]'(by decide), batch14[0]'(by decide), batch14[4]'(by decide),
  batch14[9]'(by decide), batch14[18]'(by decide), batch14[22]'(by decide), batch14[23]'(by decide), batch14[48]'(by decide), batch14[49]'(by decide),
  batch14[55]'(by decide), batch14[59]'(by decide), batch15[39]'(by decide), batch15[44]'(by decide), batch15[51]'(by decide), batch15[63]'(by decide),
  batch16[9]'(by decide), batch16[56]'(by decide), batch17[33]'(by decide), batch17[34]'(by decide), batch18[2]'(by decide), batch18[4]'(by decide),
  batch19[11]'(by decide), batch19[45]'(by decide), batch19[53]'(by decide), batch20[2]'(by decide), batch20[60]'(by decide), batch20[61]'(by decide),
  batch27[43]'(by decide), batch27[47]'(by decide), batch27[53]'(by decide), batch28[1]'(by decide), batch28[3]'(by decide), batch28[41]'(by decide),
  batch29[10]'(by decide), batch29[11]'(by decide), batch30[28]'(by decide), batch30[50]'(by decide), batch32[2]'(by decide), batch32[5]'(by decide),
  batch32[6]'(by decide), batch33[34]'(by decide), batch33[54]'(by decide), batch33[56]'(by decide), batch34[24]'(by decide), batch34[50]'(by decide),
  batch34[54]'(by decide), batch34[55]'(by decide), batch35[20]'(by decide), batch35[48]'(by decide), batch35[53]'(by decide), batch37[32]'(by decide),
  batch37[46]'(by decide), batch37[50]'(by decide), batch37[63]'(by decide), batch39[1]'(by decide), batch39[2]'(by decide), batch39[10]'(by decide),
  batch39[36]'(by decide), batch39[60]'(by decide), batch40[2]'(by decide), batch40[3]'(by decide), batch40[7]'(by decide), batch47[8]'(by decide),
  batch51[42]'(by decide), batch51[50]'(by decide), batch52[22]'(by decide), batch52[23]'(by decide), batch52[25]'(by decide), batch52[32]'(by decide),
  batch52[37]'(by decide), batch53[55]'(by decide), batch53[56]'(by decide), batch54[1]'(by decide), batch54[4]'(by decide), batch54[31]'(by decide),
  batch54[36]'(by decide), batch59[20]'(by decide), batch63[18]'(by decide), batch78[40]'(by decide), batch81[28]'(by decide), batch82[15]'(by decide),
  batch82[19]'(by decide), batch82[20]'(by decide), batch86[38]'(by decide)
]
  ears := #[]
  accepted := localKeys296.contains
  exactCore := true

private def localIndex296 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901592535575, 2, [0, 1, 3, 4, 6], 23⟩, ⟨17901626147343, 3, [9], 29⟩, ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17905853948439, 3, [0, 1, 4, 7], 22⟩, ⟨17910149431831, 3, [5, 6, 7, 9], 25⟩, ⟨17918738907663, 3, [1, 5, 7, 9], 21⟩,
  ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨20100582294031, 3, [2, 3, 8], 19⟩, ⟨22300679225879, 3, [5, 7, 8, 9], 15⟩, ⟨26697652060687, 3, [1, 5, 8], 17⟩, ⟨26701946962455, 3, [0, 5, 8], 15⟩, ⟨17901559046935, 3, [0, 3, 4, 9], 33⟩,
  ⟨17901575815959, 3, [0, 5, 8, 9], 34⟩, ⟨17901592592951, 3, [0, 3, 9], 27⟩, ⟨17901592855063, 3, [3, 5, 6, 7], 27⟩, ⟨17901609370135, 3, [3, 4, 5], 25⟩, ⟨17901626147383, 2, [0, 4, 5, 6, 9], 23⟩, ⟨17901626155543, 2, [3, 4, 6, 7, 8], 23⟩,
  ⟨17901626671639, 2, [3, 5, 6, 7, 8], 23⟩, ⟨17901642924567, 3, [4, 5, 6], 25⟩, ⟨17901659701783, 3, [3, 6, 8], 26⟩, ⟨17902632780319, 3, [1, 2, 5, 9], 31⟩, ⟨17902632780335, 3, [0, 1, 5, 9], 35⟩, ⟨17902632780559, 3, [1, 5, 7, 9], 35⟩,
  ⟨17902632788495, 2, [1, 2, 4, 5, 9], 28⟩, ⟨17902633042447, 3, [1, 5, 7, 9], 33⟩, ⟨17902633247255, 2, [0, 1, 3, 4, 5], 26⟩, ⟨17902633304591, 3, [1, 5, 7, 9], 33⟩, ⟨17902649557519, 3, [1, 7, 9], 26⟩, ⟨17902649557527, 3, [4, 5, 9], 23⟩,
  ⟨17902666334735, 2, [1, 2, 3, 5, 9], 24⟩, ⟨17902699889175, 2, [3, 6, 7, 8, 9], 23⟩, ⟨17903706522167, 3, [0, 5, 7, 9], 31⟩, ⟨17903706522391, 3, [0, 5, 7, 9], 41⟩, ⟨17903706530327, 2, [0, 4, 5, 7, 9], 22⟩, ⟨17903706784279, 3, [4, 5, 7, 9], 23⟩,
  ⟨17903707046423, 3, [0, 5, 7, 9], 25⟩, ⟨17903740076567, 2, [3, 5, 6, 7, 9], 22⟩, ⟨17904780263951, 3, [5, 7, 9], 23⟩, ⟨17904780263959, 3, [0, 5, 7, 9], 31⟩, ⟨17905854464791, 3, [0, 3, 5, 9], 27⟩, ⟨17905854726679, 3, [3, 4, 5, 7], 31⟩,
  ⟨17906927747599, 3, [1, 2, 5, 9], 29⟩, ⟨17910148973111, 3, [0, 7, 9], 21⟩, ⟨17910148981271, 3, [0, 4, 7], 23⟩, ⟨17910149235223, 3, [3, 4, 7, 9], 33⟩, ⟨17911222714895, 2, [0, 1, 3, 7, 9], 20⟩, ⟨17911222714903, 3, [0, 3, 7, 9], 35⟩,
  ⟨18451314852407, 3, [0, 5, 8, 9], 19⟩, ⟨18451314852631, 3, [5, 7, 8], 25⟩, ⟨18451314860567, 3, [0, 4, 7, 8], 30⟩, ⟨18451315114519, 3, [5, 7, 8], 19⟩, ⟨18451315376663, 3, [0, 5, 7, 8], 30⟩, ⟨18451348406807, 2, [0, 2, 3, 6, 7], 18⟩,
  ⟨18452388594191, 2, [1, 5, 7, 9], 18⟩, ⟨18452388594199, 2, [0, 1, 7, 8, 9], 18⟩, ⟨19001070666295, 3, [0, 5, 7], 25⟩, ⟨19001071387159, 3, [0, 2, 5, 7], 21⟩, ⟨19002144342807, 3, [0, 3, 5, 9], 25⟩, ⟨19002144408079, 2, [1, 3, 5, 7, 9], 17⟩,
  ⟨19002144408087, 3, [3, 7, 8, 9], 29⟩, ⟨20100582294071, 2, [0, 3, 4, 7, 8], 16⟩, ⟨20100582556183, 2, [0, 3, 4, 7, 8], 16⟩, ⟨20100582752791, 3, [0, 5, 7], 17⟩, ⟨20100615782935, 3, [0, 2, 8, 9], 18⟩, ⟨20101655970583, 3, [0, 8, 9], 17⟩,
  ⟨20101655978519, 3, [4, 6, 7, 9], 22⟩, ⟨20101656035863, 3, [0, 8, 9], 17⟩, ⟨20104877261335, 2, [0, 2, 3, 6, 7], 16⟩, ⟨20117762097943, 3, [0, 7, 9], 23⟩, ⟨20118835839511, 2, [0, 2, 6, 7, 9], 16⟩, ⟨22300679225871, 3, [5, 7, 8, 9], 15⟩,
  ⟨22303900451607, 3, [0, 3, 5, 7], 33⟩, ⟨22303900516887, 3, [0, 3, 5, 7], 33⟩, ⟨22316785353495, 3, [0, 3, 7, 9], 19⟩, ⟨26697652060727, 3, [0, 7, 8], 17⟩, ⟨26697652060951, 3, [0, 8, 9], 19⟩, ⟨26697652322839, 3, [4, 5, 7, 8], 16⟩,
  ⟨26697685615127, 3, [3, 6, 7, 8], 16⟩, ⟨26698726261271, 2, [5, 6, 7, 8, 9], 14⟩, ⟨26714831872535, 2, [0, 4, 7, 8], 14⟩, ⟨26714832126487, 2, [0, 2, 7, 8, 9], 14⟩, ⟨26715905606167, 2, [5, 6, 7, 8, 9], 14⟩, ⟨17901593117463, 3, [3, 5, 6, 7], 31⟩,
  ⟨17902632780599, 3, [0, 3, 7, 9], 29⟩, ⟨17902632788535, 3, [0, 4, 7, 9], 40⟩, ⟨17902633042487, 3, [0, 5, 7, 9], 33⟩, ⟨17902633042711, 3, [0, 5, 7, 9], 29⟩, ⟨17902633050647, 3, [0, 1, 4, 5], 30⟩, ⟨17902633304631, 3, [0, 5, 7, 9], 33⟩,
  ⟨17902633566743, 3, [0, 1, 3, 5], 17⟩, ⟨17902649557559, 3, [0, 7, 9], 26⟩, ⟨17902649565719, 3, [4, 8, 9], 26⟩, ⟨17902649819671, 2, [4, 5, 7, 8, 9], 26⟩, ⟨17902650081815, 3, [5, 8, 9], 26⟩, ⟨17902666334999, 3, [0, 3, 5, 9], 35⟩,
  ⟨17902666859031, 3, [3, 5, 6, 7], 31⟩, ⟨17906927747639, 3, [0, 5, 9], 17⟩, ⟨17919812649527, 3, [0, 5, 7, 9], 35⟩, ⟨20100582294295, 3, [0, 3, 9], 23⟩, ⟨22299606074135, 3, [0, 3, 5, 7], 25⟩, ⟨22300679226135, 3, [5, 7, 8, 9], 29⟩,
  ⟨22300679234071, 2, [4, 5, 7, 8, 9], 16⟩, ⟨22300679291415, 3, [5, 7, 8, 9], 29⟩, ⟨26698725810711, 2, [4, 6, 7, 8, 9], 15⟩
]

private theorem localIndexSound296 : checkSeedIndex localPlan296 localIndex296 = true :=
  index_of_summary_map localPlan296 (by decide +kernel)

private def localTags296 : Array Nat :=
  #[
  2969248110027757063383897408405693854028420031537414152, 398742181542811214377514181713533889759348306269859545120, 398071801064873090296032245853673139989797664989702983740, 399316870293639196000069738196243160996112308853804044343,
  398838057603846137354981265839928962826031154164466978883, 3831295851486814617343983044943418235210834589661990972, 3166827145798426358646695048327041624515850235793768489, 397401324034363070500324654464622079149247924954326302754,
  2490341791984619474347044333732845067443371867452149766, 402190400276375713441792994926403448138925800966974341151, 399029663391436591153768013459443125807656141135313375295, 399885623886228774865927447785096018850780884621698797628,
  399316971137252171832371094250496618420798670875488686153, 2490341791983227039291031431159517977758178320192376900, 402190397353372438779987158519033782706359761655109255199, 398263415620959045234191778699584899779301474846914646078,
  399694061943620538758632654406702230202828542407519703100, 399316974060255446494176930657866283853365554612283510857, 2969248110027757085036099515075471520214488651646373950, 3831295943233482348874426947038836370206592773558173728,
  393665781385783069460728423806360726830262854813198450729, 3831295851486814617343983044943342565509482891107766365, 3927078284405473330675456414613664157525862885920210985, 393953171067011894640098432880339551665641330243172761642,
  3065036388862362857052744223633632371310722250929082368, 397688668410646791714048581428207322152572610250914529313, 397592880130897863193729225790448636858819272214468235312, 1245159934552347075015483951580292579752248176756592738,
  3927078284404074068174510350563953649944489787382759442, 395964583157370391186462384969573604614542742556418703402, 478972085685111512789456504010279316321578489839751169, 3831295851486814617343983044943342565509482891107762189,
  3927078284405472990382704820728759082301408174907457577, 3735507572653607745867753413137196189798633209798000682, 3831295943166580453592354358591049077732728985937838120, 395294103204749144550447789357031960215177348765822091305,
  3927078284404074068174510350563953649944489787650740319, 4022860717232131920686241737094672768431707732226801706, 400274691789726509880967527591857409539100076786305663019, 326345766531703357734748377518092
]

private theorem localCoverage296 :
    indexedCliqueCoverage localPlan296 localIndex296 17902632780295 34977393500991 localTags296 = true := by decide +kernel

theorem localCovered296 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902632780295 x) (upper : packedSubset x 34977393500991)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan296 localIndex296 localIndexSound296
    localCoverage296 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows296 kept (equal rfl ▸ correct) noClique

private def localKeys297 : List Nat := [17902632780439, 17902632780695, 17902633304727, 17902633304983, 17902666334871, 17906927747735, 17906928272023, 17906961302167, 17919812649623, 17919812649879, 17919813173911, 17919813174167, 17924107616919, 17924108141207]

private def localRows297 : List LiftReceipt := [liftRows132[26]'(by decide), liftRows133[4]'(by decide), liftRows133[0]'(by decide), liftRows133[6]'(by decide), liftRows132[30]'(by decide), liftRows132[28]'(by decide), liftRows133[2]'(by decide), liftRows132[31]'(by decide), liftRows132[27]'(by decide), liftRows133[5]'(by decide), liftRows133[1]'(by decide), liftRows133[7]'(by decide), liftRows132[29]'(by decide), liftRows133[3]'(by decide)]

private theorem alignedRows297 :
    localRows297.map (fun row => row.record.core) = localKeys297 := by rfl

private def localPlan297 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[54]'(by decide), batch1[0]'(by decide), batch1[50]'(by decide), batch2[2]'(by decide), batch2[60]'(by decide), batch6[50]'(by decide),
  batch7[25]'(by decide), batch9[8]'(by decide), batch14[3]'(by decide), batch14[15]'(by decide), batch14[45]'(by decide), batch15[22]'(by decide),
  batch15[42]'(by decide), batch18[2]'(by decide), batch20[61]'(by decide), batch27[30]'(by decide), batch27[45]'(by decide), batch32[1]'(by decide),
  batch34[24]'(by decide), batch34[49]'(by decide), batch37[50]'(by decide), batch37[63]'(by decide), batch38[56]'(by decide), batch39[2]'(by decide),
  batch39[36]'(by decide), batch39[60]'(by decide), batch39[61]'(by decide), batch39[63]'(by decide), batch47[8]'(by decide), batch51[51]'(by decide),
  batch54[31]'(by decide), batch54[36]'(by decide), batch58[29]'(by decide), batch81[25]'(by decide), batch81[27]'(by decide), batch82[15]'(by decide),
  batch82[20]'(by decide), batch86[36]'(by decide)
]
  ears := #[]
  accepted := localKeys297.contains
  exactCore := true

private def localIndex297 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17910149431831, 3, [5, 6, 7, 9], 25⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨17901558981527, 2, [0, 3, 4, 5, 6], 28⟩, ⟨17901559038647, 3, [0, 3, 5, 9], 35⟩, ⟨17901559235479, 3, [0, 3, 5, 9], 35⟩, ⟨17901575750551, 3, [0, 3, 8, 9], 35⟩,
  ⟨17901576274583, 2, [0, 1, 3, 5, 6], 25⟩, ⟨17901626147479, 2, [0, 3, 4, 5, 6], 23⟩, ⟨17902632780431, 3, [1, 5, 7, 9], 39⟩, ⟨17902632977047, 3, [0, 1, 3, 5], 29⟩, ⟨17902649492119, 2, [3, 4, 5, 8, 9], 25⟩, ⟨17903706456983, 3, [0, 3, 7, 9], 35⟩,
  ⟨17903706522263, 2, [0, 3, 5, 7, 9], 22⟩, ⟨17905854464791, 3, [0, 3, 5, 9], 27⟩, ⟨17911222714903, 3, [0, 3, 7, 9], 35⟩, ⟨18451314787223, 3, [1, 3, 8], 21⟩, ⟨18451314852503, 2, [0, 2, 3, 4, 5], 18⟩, ⟨19002144342679, 3, [0, 3, 5, 9], 33⟩,
  ⟨20100615782935, 3, [0, 2, 8, 9], 18⟩, ⟨20101655970455, 2, [3, 4, 7, 8, 9], 16⟩, ⟨22303900516887, 3, [0, 3, 5, 7], 33⟩, ⟨22316785353495, 3, [0, 3, 7, 9], 19⟩, ⟨26697651995543, 3, [0, 3, 8, 9], 17⟩, ⟨26697652060951, 3, [0, 8, 9], 19⟩,
  ⟨26697685615127, 3, [3, 6, 7, 8], 16⟩, ⟨26698726261271, 2, [5, 6, 7, 8, 9], 14⟩, ⟨26698759291415, 3, [5, 6, 8, 9], 17⟩, ⟨26714831864471, 2, [0, 2, 7, 8, 9], 14⟩, ⟨17901593117463, 3, [3, 5, 6, 7], 31⟩, ⟨17902632788631, 3, [3, 4, 6, 7], 30⟩,
  ⟨17902666334999, 3, [0, 3, 5, 9], 35⟩, ⟨17902666859031, 3, [3, 5, 6, 7], 31⟩, ⟨17905854006167, 3, [0, 3, 5, 9], 27⟩, ⟨22299606008727, 3, [0, 3, 5, 7], 27⟩, ⟨22299606074007, 3, [0, 3, 5, 7], 23⟩, ⟨22300679226135, 3, [5, 7, 8, 9], 29⟩,
  ⟨22300679291415, 3, [5, 7, 8, 9], 29⟩, ⟨26698725802647, 3, [7, 8, 9], 19⟩
]

private theorem localIndexSound297 : checkSeedIndex localPlan297 localIndex297 = true :=
  index_of_summary_map localPlan297 (by decide +kernel)

private def localTags297 : Array Nat :=
  #[
  2969248110027757063383897408405693854028420031537414152, 394144735933380237948916976491573223126457844382855921696, 393953149145223253462022382039236330067366511145917616145, 394240518275065147091136505168298245165016766221747359760,
  394144712549131033202484979001200542483203063788019453971, 3831295851486814617343983044943417792481376854525087761, 3166778916132878122186892726803262980727784026866843689, 393857365250536745717376169918137700444152789568573603874,
  3256601254607680139049144342970455339974107201629196289, 3741467667317674049988969598687948728669672105365209127, 3166758455444467007816750004631400756110805143403429928, 393857365250536745717370977621279165616524259072244383778,
  392324868248124617697404645514468733513196783825435754535, 478972085685111512721955139520283120072524765118009356, 3831295851486814617343983044943342565509482891107762189, 3927078284405461420569341693045807638416730336422133801,
  392995327740079766894961993949653559791949178751739953194, 3927078284404074068174510350563953649944489787650281502, 4022860717232131920509700395453110242707606600472526890, 395006722290991380708416257069029693365991195772361572395,
  75706591462034581491717
]

private theorem localCoverage297 :
    indexedCliqueCoverage localPlan297 localIndex297 17902632780423 34977393501119 localTags297 = true := by decide +kernel

theorem localCovered297 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902632780423 x) (upper : packedSubset x 34977393501119)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan297 localIndex297 localIndexSound297
    localCoverage297 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows297 kept (equal rfl ▸ correct) noClique

private def localKeys298 : List Nat := []

private def localRows298 : List LiftReceipt := []

private theorem alignedRows298 :
    localRows298.map (fun row => row.record.core) = localKeys298 := by rfl

private def localPlan298 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[33]'(by decide), batch1[62]'(by decide), batch2[3]'(by decide), batch2[7]'(by decide), batch3[11]'(by decide), batch3[40]'(by decide),
  batch7[4]'(by decide), batch8[9]'(by decide), batch13[63]'(by decide), batch14[1]'(by decide), batch14[2]'(by decide), batch14[4]'(by decide),
  batch14[9]'(by decide), batch15[40]'(by decide), batch17[48]'(by decide)
]
  ears := #[]
  accepted := localKeys298.contains
  exactCore := true

private def localIndex298 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626147343, 3, [9], 29⟩, ⟨17901559038575, 2, [0, 1, 3, 5, 9], 29⟩, ⟨17901559038671, 3, [1, 2, 5, 9], 33⟩, ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559300687, 2, [0, 1, 3, 5, 7], 27⟩, ⟨17901559562831, 3, [1, 3, 5, 7], 33⟩,
  ⟨17901575815759, 2, [0, 4, 5, 9], 25⟩, ⟨17901592592975, 2, [1, 2, 3, 5, 9], 24⟩, ⟨17902632780319, 3, [1, 2, 5, 9], 31⟩, ⟨17902632780367, 3, [1, 2, 5, 9], 21⟩, ⟨17902632780375, 3, [0, 1, 3, 5], 37⟩, ⟨17902632780559, 3, [1, 5, 7, 9], 35⟩,
  ⟨17902632788495, 2, [1, 2, 4, 5, 9], 28⟩, ⟨17903706522191, 2, [1, 3, 5, 7, 9], 22⟩, ⟨17905854005839, 3, [1, 2, 5, 9], 29⟩
]

private theorem localIndexSound298 : checkSeedIndex localPlan298 localIndex298 = true :=
  index_of_summary_map localPlan298 (by decide +kernel)

private def localTags298 : Array Nat :=
  #[
  2298771080231360411963249405654127796672072816685219847, 392707976056577766991386045241907990280517021136139714585, 4405930526062884770571535709025078331235413788050133004, 305211248650
]

private theorem localCoverage298 :
    indexedCliqueCoverage localPlan298 localIndex298 17902632780359 34977393501183 localTags298 = true := by decide +kernel

theorem localCovered298 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902632780359 x) (upper : packedSubset x 34977393501183)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan298 localIndex298 localIndexSound298
    localCoverage298 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows298 kept (equal rfl ▸ correct) noClique

private def localKeys299 : List Nat := [17902632784407, 17902632784663]

private def localRows299 : List LiftReceipt := [liftRows133[8]'(by decide), liftRows133[9]'(by decide)]

private theorem alignedRows299 :
    localRows299.map (fun row => row.record.core) = localKeys299 := by rfl

private def localPlan299 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch1[50]'(by decide), batch2[2]'(by decide), batch2[3]'(by decide), batch2[7]'(by decide), batch2[26]'(by decide), batch2[34]'(by decide),
  batch2[60]'(by decide), batch3[2]'(by decide), batch3[30]'(by decide), batch6[50]'(by decide), batch6[57]'(by decide), batch7[7]'(by decide),
  batch7[11]'(by decide), batch8[16]'(by decide), batch9[8]'(by decide), batch9[12]'(by decide), batch13[63]'(by decide), batch14[3]'(by decide),
  batch14[4]'(by decide), batch14[8]'(by decide), batch14[21]'(by decide), batch14[59]'(by decide), batch15[22]'(by decide), batch15[42]'(by decide),
  batch15[44]'(by decide), batch15[49]'(by decide), batch17[42]'(by decide), batch17[43]'(by decide), batch17[53]'(by decide), batch20[61]'(by decide),
  batch27[30]'(by decide), batch27[45]'(by decide), batch27[47]'(by decide), batch27[51]'(by decide), batch30[33]'(by decide), batch32[1]'(by decide),
  batch33[37]'(by decide), batch39[2]'(by decide), batch51[40]'(by decide), batch51[45]'(by decide), batch51[46]'(by decide), batch51[47]'(by decide),
  batch51[53]'(by decide), batch52[20]'(by decide), batch52[24]'(by decide), batch62[6]'(by decide), batch62[14]'(by decide), batch62[15]'(by decide),
  batch63[19]'(by decide), batch82[15]'(by decide), batch82[18]'(by decide), batch86[37]'(by decide)
]
  ears := #[]
  accepted := localKeys299.contains
  exactCore := true

private def localIndex299 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901558981527, 2, [0, 3, 4, 5, 6], 28⟩, ⟨17901559038647, 3, [0, 3, 5, 9], 35⟩, ⟨17901559038671, 3, [1, 2, 5, 9], 33⟩, ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559042647, 3, [0, 2, 3, 9], 39⟩, ⟨17901559046935, 3, [0, 3, 4, 9], 33⟩,
  ⟨17901559235479, 3, [0, 3, 5, 9], 35⟩, ⟨17901559239319, 2, [0, 3, 4, 5, 9], 27⟩, ⟨17901559501463, 3, [0, 3, 5, 9], 33⟩, ⟨17901575750551, 3, [0, 3, 8, 9], 35⟩, ⟨17901575754391, 3, [0, 8, 9], 28⟩, ⟨17901575815959, 3, [0, 5, 8, 9], 34⟩,
  ⟨17901575819799, 3, [0, 4, 8, 9], 34⟩, ⟨17901592597015, 3, [0, 3, 6, 9], 32⟩, ⟨17901626147479, 2, [0, 3, 4, 5, 6], 23⟩, ⟨17901626151447, 3, [0, 3, 4, 9], 24⟩, ⟨17902632780319, 3, [1, 2, 5, 9], 31⟩, ⟨17902632780431, 3, [1, 5, 7, 9], 39⟩,
  ⟨17902632780559, 3, [1, 5, 7, 9], 35⟩, ⟨17902632784399, 3, [1, 3, 7, 9], 33⟩, ⟨17902633243159, 3, [0, 5, 7, 9], 29⟩, ⟨17902699889175, 2, [3, 6, 7, 8, 9], 23⟩, ⟨17903706456983, 3, [0, 3, 7, 9], 35⟩, ⟨17903706522263, 2, [0, 3, 5, 7, 9], 22⟩,
  ⟨17903706522391, 3, [0, 5, 7, 9], 41⟩, ⟨17903706526231, 3, [0, 7, 9], 23⟩, ⟨17905853944471, 3, [0, 3, 7, 9], 31⟩, ⟨17905853944599, 3, [0, 3, 7, 9], 29⟩, ⟨17905854009879, 3, [0, 3, 7, 9], 39⟩, ⟨17911222714903, 3, [0, 3, 7, 9], 35⟩,
  ⟨18451314787223, 3, [1, 3, 8], 21⟩, ⟨18451314852503, 2, [0, 2, 3, 4, 5], 18⟩, ⟨18451314852631, 3, [5, 7, 8], 25⟩, ⟨18451314856471, 3, [0, 4, 9], 19⟩, ⟨19001070670359, 3, [0, 3, 8], 19⟩, ⟨19002144342679, 3, [0, 3, 5, 9], 33⟩,
  ⟨20100582298135, 2, [0, 3, 4, 8, 9], 16⟩, ⟨26697652060951, 3, [0, 8, 9], 19⟩, ⟨17902632727191, 3, [0, 3, 4, 9], 40⟩, ⟨17902632784439, 3, [0, 3, 7, 9], 37⟩, ⟨17902632784463, 3, [0, 1, 7, 9], 39⟩, ⟨17902632784535, 3, [0, 3, 9], 17⟩,
  ⟨17902632792599, 3, [0, 4, 9], 35⟩, ⟨17902632981271, 3, [0, 4, 7, 9], 33⟩, ⟨17902633046551, 2, [0, 3, 4, 7, 9], 28⟩, ⟨17918738846615, 3, [0, 5, 6, 7], 25⟩, ⟨17918738911895, 3, [0, 3, 7, 9], 25⟩, ⟨17918738912023, 3, [0, 3, 7, 9], 23⟩,
  ⟨17919812653591, 3, [0, 3, 7, 9], 31⟩, ⟨22300679226135, 3, [5, 7, 8, 9], 29⟩, ⟨22300679229975, 3, [0, 7, 9], 19⟩, ⟨26698725806615, 3, [0, 3, 9], 15⟩
]

private theorem localIndexSound299 : checkSeedIndex localPlan299 localIndex299 = true :=
  index_of_summary_map localPlan299 (by decide +kernel)

private def localTags299 : Array Nat :=
  #[
  2394559359065967566777140790297240270102682377398976518, 397203756689713469363800340487582977779448073685680717850, 394240481828111225104843278034254529225571081043145134130, 1724076483106929646393377962413726781761017615460470828,
  4022860717232131899340382847367440085295850725666455571, 394336280337747206326172489632595865360631738382332919851, 478972085685111491454308395396156051996260227594522637, 3831295851486814617343983044943342565509482891107762189,
  393282673576593985366734887712726910894593845579712364585, 1819864762097626364784643439009217481099265368274702344, 396245939669119500001839602419936574262321926415991767064, 393091105787956896128067819182866906158878016984102211633,
  293387776117425742397083176652860141737019049538228230, 103858006099475628907915745575227458406614167322628
]

private theorem localCoverage299 :
    indexedCliqueCoverage localPlan299 localIndex299 17902632784391 34977393505279 localTags299 = true := by decide +kernel

theorem localCovered299 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902632784391 x) (upper : packedSubset x 34977393505279)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan299 localIndex299 localIndexSound299
    localCoverage299 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows299 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8

namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys300 : List Nat := [17902632782359, 17902632782615, 17902633044503, 17919812651543, 17919812651799, 17919812913687]

private def localRows300 : List LiftReceipt := [liftRows133[10]'(by decide), liftRows133[14]'(by decide), liftRows133[12]'(by decide), liftRows133[11]'(by decide), liftRows133[15]'(by decide), liftRows133[13]'(by decide)]

private theorem alignedRows300 :
    localRows300.map (fun row => row.record.core) = localKeys300 := by rfl

private def localPlan300 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[34]'(by decide), batch1[56]'(by decide), batch2[2]'(by decide), batch2[3]'(by decide), batch2[7]'(by decide), batch2[18]'(by decide),
  batch2[19]'(by decide), batch2[20]'(by decide), batch2[21]'(by decide), batch3[25]'(by decide), batch3[35]'(by decide), batch6[55]'(by decide),
  batch6[63]'(by decide), batch7[22]'(by decide), batch8[14]'(by decide), batch9[8]'(by decide), batch14[3]'(by decide), batch14[4]'(by decide),
  batch14[7]'(by decide), batch14[15]'(by decide), batch14[20]'(by decide), batch14[45]'(by decide), batch14[47]'(by decide), batch14[59]'(by decide),
  batch15[26]'(by decide), batch15[28]'(by decide), batch15[47]'(by decide), batch17[59]'(by decide), batch19[10]'(by decide), batch20[2]'(by decide),
  batch20[61]'(by decide), batch27[32]'(by decide), batch27[47]'(by decide), batch27[49]'(by decide), batch32[1]'(by decide), batch32[2]'(by decide),
  batch32[3]'(by decide), batch33[54]'(by decide), batch34[49]'(by decide), batch34[52]'(by decide), batch37[63]'(by decide), batch39[2]'(by decide),
  batch39[10]'(by decide), batch39[59]'(by decide), batch41[10]'(by decide), batch51[43]'(by decide), batch51[44]'(by decide), batch51[49]'(by decide),
  batch51[51]'(by decide), batch51[52]'(by decide), batch52[23]'(by decide), batch52[25]'(by decide), batch82[15]'(by decide), batch82[17]'(by decide)
]
  ears := #[]
  accepted := localKeys300.contains
  exactCore := true

private def localIndex300 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17901558983447, 3, [0, 1, 4, 9], 38⟩, ⟨17901559038647, 3, [0, 3, 5, 9], 35⟩, ⟨17901559038671, 3, [1, 2, 5, 9], 33⟩, ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559040591, 3, [1, 4, 9], 33⟩,
  ⟨17901559040599, 3, [0, 2, 3, 9], 39⟩, ⟨17901559040655, 3, [4, 5, 9], 33⟩, ⟨17901559040783, 3, [4, 5, 9], 33⟩, ⟨17901559499543, 3, [0, 3, 4, 5], 37⟩, ⟨17901559507479, 2, [3, 4, 5, 6, 7], 26⟩, ⟨17901575752471, 3, [0, 6, 8, 9], 30⟩,
  ⟨17901575760407, 2, [0, 1, 3, 4, 6], 25⟩, ⟨17901576014343, 2, [0, 1, 3, 4, 6], 25⟩, ⟨17901592594967, 3, [0, 3, 5, 6], 28⟩, ⟨17901626147479, 2, [0, 3, 4, 5, 6], 23⟩, ⟨17902632780431, 3, [1, 5, 7, 9], 39⟩, ⟨17902632780559, 3, [1, 5, 7, 9], 35⟩,
  ⟨17902632782351, 3, [7, 8, 9], 33⟩, ⟨17902632977047, 3, [0, 1, 3, 5], 29⟩, ⟨17902633241111, 3, [0, 3, 4, 5], 29⟩, ⟨17902649492119, 2, [3, 4, 5, 8, 9], 25⟩, ⟨17902649494039, 3, [4, 6, 8, 9], 30⟩, ⟨17902699889175, 2, [3, 6, 7, 8, 9], 23⟩,
  ⟨17903706458775, 3, [0, 3, 4, 9], 27⟩, ⟨17903706458903, 3, [0, 4, 7, 9], 32⟩, ⟨17903706524183, 2, [0, 4, 5, 7, 9], 22⟩, ⟨17905854204439, 3, [0, 4, 5, 7], 35⟩, ⟨17906927684119, 3, [0, 3, 7, 9], 35⟩, ⟨17910149235223, 3, [3, 4, 7, 9], 33⟩,
  ⟨17911222714903, 3, [0, 3, 7, 9], 35⟩, ⟨18451314789015, 2, [0, 2, 3, 5, 6], 18⟩, ⟨18451314852631, 3, [5, 7, 8], 25⟩, ⟨18451314854423, 3, [0, 7, 8], 22⟩, ⟨19002144342679, 3, [0, 3, 5, 9], 33⟩, ⟨19002144342807, 3, [0, 3, 5, 9], 25⟩,
  ⟨19002144344599, 2, [0, 3, 7, 8, 9], 17⟩, ⟨20100582556183, 2, [0, 3, 4, 7, 8], 16⟩, ⟨20101655970455, 2, [3, 4, 7, 8, 9], 16⟩, ⟨20101655972375, 3, [0, 2, 6, 9], 26⟩, ⟨22316785353495, 3, [0, 3, 7, 9], 19⟩, ⟨26697652060951, 3, [0, 8, 9], 19⟩,
  ⟨26697652322839, 3, [4, 5, 7, 8], 16⟩, ⟨26698725739031, 3, [6, 8, 9], 19⟩, ⟨17901559040919, 3, [0, 3, 4, 5], 35⟩, ⟨17902632782391, 3, [0, 4, 5, 9], 45⟩, ⟨17902632782487, 3, [0, 3, 4, 5], 17⟩, ⟨17902632786455, 3, [0, 3, 4, 9], 41⟩,
  ⟨17902632788631, 3, [3, 4, 6, 7], 30⟩, ⟨17902632790551, 3, [0, 1, 3, 4], 26⟩, ⟨17902633042711, 3, [0, 5, 7, 9], 29⟩, ⟨17902633050647, 3, [0, 1, 4, 5], 30⟩, ⟨22300679226135, 3, [5, 7, 8, 9], 29⟩, ⟨22300679227927, 3, [5, 7, 8, 9], 25⟩
]

private theorem localIndexSound300 : checkSeedIndex localPlan300 localIndex300 = true :=
  index_of_summary_map localPlan300 (by decide +kernel)

private def localTags300 : Array Nat :=
  #[
  2298771080231360411963252728277938890506173618462261260, 4501768496800599000376152045404177440928872420400037913, 396437508919280524934621166974007898728209469517260460075, 1825854087353364325176411959217899684894335511149613109,
  4118643150060188369397556847851211903877053527262560280, 4501768496800599000376152050354804286609083592709111855, 394240483289635158076714415264634317746171513819018629163, 4405930526064281970146654983406358305670694776738086930,
  3735507572652208823695905100241729135252973076922302469, 3831295942787459958572316390097209519281087624126201896, 394719410069037131120754134828664744380916172487907737641, 4405930526062884770555962150929734350279427686958764055,
  3735507572652208823695905100241729135252973076922302469, 397401303481504274433059088040142207392428459748898701352, 396922359255294099181317612349766889331657171986072866854, 4405930526062884749283118910894278191583536010788016130,
  392893611518656777284838543005063701490535610378415837190, 383128361468059744138324392583028232432212832778915843, 766258003220477955812890639731319375397268330640244782, 287354697649812967665210498314908350166505884385280003,
  1882725338240567345156
]

private theorem localCoverage300 :
    indexedCliqueCoverage localPlan300 localIndex300 17902632782343 34977393507327 localTags300 = true := by decide +kernel

theorem localCovered300 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902632782343 x) (upper : packedSubset x 34977393507327)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan300 localIndex300 localIndexSound300
    localCoverage300 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows300 kept (equal rfl ▸ correct) noClique

private def localKeys301 : List Nat := []

private def localRows301 : List LiftReceipt := []

private theorem alignedRows301 :
    localRows301.map (fun row => row.record.core) = localKeys301 := by rfl

private def localPlan301 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch2[3]'(by decide), batch2[7]'(by decide), batch2[8]'(by decide), batch2[10]'(by decide), batch2[11]'(by decide), batch2[15]'(by decide),
  batch2[18]'(by decide), batch2[20]'(by decide), batch2[21]'(by decide), batch13[57]'(by decide), batch14[3]'(by decide), batch14[4]'(by decide),
  batch14[5]'(by decide), batch14[6]'(by decide), batch14[7]'(by decide), batch51[46]'(by decide), batch51[48]'(by decide)
]
  ears := #[]
  accepted := localKeys301.contains
  exactCore := true

private def localIndex301 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901559038671, 3, [1, 2, 5, 9], 33⟩, ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559039519, 3, [1, 5, 9], 33⟩, ⟨17901559039567, 2, [1, 2, 3, 5, 9], 30⟩, ⟨17901559039575, 3, [0, 4, 9], 33⟩, ⟨17901559039767, 3, [0, 3, 5], 32⟩,
  ⟨17901559040591, 3, [1, 4, 9], 33⟩, ⟨17901559040655, 3, [4, 5, 9], 33⟩, ⟨17901559040783, 3, [4, 5, 9], 33⟩, ⟨17902632717847, 3, [0, 3, 4, 6], 31⟩, ⟨17902632780431, 3, [1, 5, 7, 9], 39⟩, ⟨17902632780559, 3, [1, 5, 7, 9], 35⟩,
  ⟨17902632781327, 3, [1, 3, 7, 9], 33⟩, ⟨17902632781335, 3, [3, 4, 9], 33⟩, ⟨17902632782351, 3, [7, 8, 9], 33⟩, ⟨17902632784463, 3, [0, 1, 7, 9], 39⟩, ⟨17902632785423, 3, [1, 4, 7, 9], 43⟩
]

private theorem localIndexSound301 : checkSeedIndex localPlan301 localIndex301 = true :=
  index_of_summary_map localPlan301 (by decide +kernel)

private def localTags301 : Array Nat :=
  #[
  392516424253092540397498259667287131077351354854894469131, 293343931269012522096312674381775749347571735376166915, 392606207313019522191275904501403227466695045707350278148, 392324850619406440081978927935923823175299051070775562242,
  4405930526064281289415442722402756459651939402904895559, 393564078317785603681648352984641999446720244226305232901, 383128269899824558751502588717766517933378884765945866, 393180954432569131445780408707607708131601746342512427054,
  392995330572050002435636968593461951186007558747437862926, 392899536447231148403863308066148593425900428299449139203, 6892969898159070332828900392963
]

private theorem localCoverage301 :
    indexedCliqueCoverage localPlan301 localIndex301 17902632781319 34977393508351 localTags301 = true := by decide +kernel

theorem localCovered301 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902632781319 x) (upper : packedSubset x 34977393508351)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan301 localIndex301 localIndexSound301
    localCoverage301 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows301 kept (equal rfl ▸ correct) noClique

private def localKeys302 : List Nat := [17902632911383, 17902632911415, 17902632911511, 17906927878679, 17906927878807]

private def localRows302 : List LiftReceipt := [liftRows133[16]'(by decide), liftRows133[18]'(by decide), liftRows133[19]'(by decide), liftRows133[17]'(by decide), liftRows133[20]'(by decide)]

private theorem alignedRows302 :
    localRows302.map (fun row => row.record.core) = localKeys302 := by rfl

private def localPlan302 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch1[62]'(by decide), batch2[2]'(by decide), batch2[3]'(by decide), batch2[7]'(by decide), batch2[8]'(by decide), batch2[10]'(by decide),
  batch2[11]'(by decide), batch2[15]'(by decide), batch2[18]'(by decide), batch2[19]'(by decide), batch2[20]'(by decide), batch2[21]'(by decide),
  batch2[26]'(by decide), batch2[34]'(by decide), batch2[55]'(by decide), batch3[11]'(by decide), batch3[18]'(by decide), batch3[40]'(by decide),
  batch3[51]'(by decide), batch7[4]'(by decide), batch7[7]'(by decide), batch7[17]'(by decide), batch7[18]'(by decide), batch7[25]'(by decide),
  batch8[8]'(by decide), batch8[9]'(by decide), batch8[19]'(by decide), batch8[23]'(by decide), batch9[7]'(by decide), batch9[8]'(by decide),
  batch9[18]'(by decide), batch9[23]'(by decide), batch13[63]'(by decide), batch14[0]'(by decide), batch14[2]'(by decide), batch14[3]'(by decide),
  batch14[4]'(by decide), batch14[5]'(by decide), batch14[6]'(by decide), batch14[7]'(by decide), batch14[9]'(by decide), batch14[12]'(by decide),
  batch14[13]'(by decide), batch14[18]'(by decide), batch14[23]'(by decide), batch14[45]'(by decide), batch15[39]'(by decide), batch15[42]'(by decide),
  batch15[44]'(by decide), batch15[59]'(by decide), batch19[61]'(by decide), batch21[38]'(by decide), batch27[45]'(by decide), batch27[47]'(by decide),
  batch27[61]'(by decide), batch30[28]'(by decide), batch30[39]'(by decide), batch30[43]'(by decide), batch33[34]'(by decide), batch33[43]'(by decide),
  batch33[47]'(by decide), batch37[50]'(by decide), batch39[1]'(by decide), batch39[6]'(by decide), batch41[3]'(by decide), batch41[6]'(by decide),
  batch41[10]'(by decide), batch41[58]'(by decide), batch41[61]'(by decide), batch42[30]'(by decide), batch51[42]'(by decide), batch51[43]'(by decide),
  batch51[45]'(by decide), batch51[46]'(by decide), batch51[48]'(by decide), batch51[50]'(by decide), batch51[51]'(by decide), batch51[53]'(by decide),
  batch52[9]'(by decide), batch52[11]'(by decide), batch52[12]'(by decide), batch52[13]'(by decide), batch52[14]'(by decide), batch52[15]'(by decide),
  batch52[17]'(by decide), batch52[20]'(by decide), batch52[22]'(by decide), batch52[23]'(by decide), batch52[31]'(by decide), batch52[32]'(by decide),
  batch52[35]'(by decide), batch53[60]'(by decide), batch59[20]'(by decide), batch62[24]'(by decide), batch63[18]'(by decide), batch63[23]'(by decide),
  batch81[12]'(by decide), batch82[20]'(by decide), batch86[36]'(by decide), batch91[45]'(by decide), batch91[46]'(by decide), batch91[47]'(by decide),
  batch91[50]'(by decide), batch91[52]'(by decide), batch92[41]'(by decide), batch93[56]'(by decide), batch98[0]'(by decide)
]
  ears := #[]
  accepted := localKeys302.contains
  exactCore := true

private def localIndex302 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901559038575, 2, [0, 1, 3, 5, 9], 29⟩, ⟨17901559038647, 3, [0, 3, 5, 9], 35⟩, ⟨17901559038671, 3, [1, 2, 5, 9], 33⟩, ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559039519, 3, [1, 5, 9], 33⟩, ⟨17901559039567, 2, [1, 2, 3, 5, 9], 30⟩,
  ⟨17901559039575, 3, [0, 4, 9], 33⟩, ⟨17901559039767, 3, [0, 3, 5], 32⟩, ⟨17901559040591, 3, [1, 4, 9], 33⟩, ⟨17901559040599, 3, [0, 2, 3, 9], 39⟩, ⟨17901559040655, 3, [4, 5, 9], 33⟩, ⟨17901559040783, 3, [4, 5, 9], 33⟩,
  ⟨17901559042647, 3, [0, 2, 3, 9], 39⟩, ⟨17901559046935, 3, [0, 3, 4, 9], 33⟩, ⟨17901559169615, 3, [1, 3, 5, 7], 25⟩, ⟨17901559300687, 2, [0, 1, 3, 5, 7], 27⟩, ⟨17901559366295, 3, [3, 4, 5, 7], 29⟩, ⟨17901559562831, 3, [1, 3, 5, 7], 33⟩,
  ⟨17901559630359, 3, [0, 3, 5, 7], 33⟩, ⟨17901575815759, 2, [0, 4, 5, 9], 25⟩, ⟨17901575815959, 3, [0, 5, 8, 9], 34⟩, ⟨17901575883287, 2, [0, 4, 6, 8, 9], 25⟩, ⟨17901575946767, 3, [4, 5, 8], 32⟩, ⟨17901576274583, 2, [0, 1, 3, 5, 6], 25⟩,
  ⟨17901592592951, 3, [0, 3, 9], 27⟩, ⟨17901592592975, 2, [1, 2, 3, 5, 9], 24⟩, ⟨17901592658583, 3, [0, 3, 5, 9], 35⟩, ⟨17901592723991, 3, [0, 3, 5, 9], 37⟩, ⟨17901626147383, 2, [0, 4, 5, 6, 9], 23⟩, ⟨17901626147479, 2, [0, 3, 4, 5, 6], 23⟩,
  ⟨17901626213143, 3, [0, 8, 9], 26⟩, ⟨17901626278423, 3, [4, 5, 6, 9], 35⟩, ⟨17902632780319, 3, [1, 2, 5, 9], 31⟩, ⟨17902632780335, 3, [0, 1, 5, 9], 35⟩, ⟨17902632780375, 3, [0, 1, 3, 5], 37⟩, ⟨17902632780431, 3, [1, 5, 7, 9], 39⟩,
  ⟨17902632780559, 3, [1, 5, 7, 9], 35⟩, ⟨17902632781327, 3, [1, 3, 7, 9], 33⟩, ⟨17902632781335, 3, [3, 4, 9], 33⟩, ⟨17902632782351, 3, [7, 8, 9], 33⟩, ⟨17902632788495, 2, [1, 2, 4, 5, 9], 28⟩, ⟨17902632847887, 3, [1, 4, 7, 9], 42⟩,
  ⟨17902632911375, 3, [1, 5, 7, 9], 25⟩, ⟨17902633042447, 3, [1, 5, 7, 9], 33⟩, ⟨17902633304591, 3, [1, 5, 7, 9], 33⟩, ⟨17902649492119, 2, [3, 4, 5, 8, 9], 25⟩, ⟨17903706522167, 3, [0, 5, 7, 9], 31⟩, ⟨17903706522263, 2, [0, 3, 5, 7, 9], 22⟩,
  ⟨17903706522391, 3, [0, 5, 7, 9], 41⟩, ⟨17903706653207, 3, [0, 5, 7, 9], 25⟩, ⟨17910149104151, 3, [0, 3, 7, 9], 37⟩, ⟨17918738973463, 3, [0, 5, 7, 9], 27⟩, ⟨18451314852503, 2, [0, 2, 3, 4, 5], 18⟩, ⟨18451314852631, 3, [5, 7, 8], 25⟩,
  ⟨18451314983447, 3, [0, 5, 8, 9], 21⟩, ⟨19001070666295, 3, [0, 5, 7], 25⟩, ⟨19001070732055, 3, [0, 3, 5, 9], 33⟩, ⟨19001070797335, 3, [0, 3, 5, 7], 25⟩, ⟨20100582294071, 2, [0, 3, 4, 7, 8], 16⟩, ⟨20100582359703, 3, [3, 7, 8], 23⟩,
  ⟨20100582425111, 3, [4, 7, 8], 18⟩, ⟨22303900516887, 3, [0, 3, 5, 7], 33⟩, ⟨26697652060727, 3, [0, 7, 8], 17⟩, ⟨26697652191767, 3, [0, 5, 8], 15⟩, ⟨17901558976407, 3, [0, 2, 4, 9], 37⟩, ⟨17901559038559, 3, [1, 4, 5, 7], 46⟩,
  ⟨17901559040919, 3, [0, 3, 4, 5], 35⟩, ⟨17901559170711, 3, [0, 4, 5, 9], 42⟩, ⟨17901559173783, 3, [0, 3, 5, 9], 33⟩, ⟨17901559693975, 3, [0, 3, 5, 7], 27⟩, ⟨17902632780599, 3, [0, 3, 7, 9], 29⟩, ⟨17902632782391, 3, [0, 4, 5, 9], 45⟩,
  ⟨17902632784439, 3, [0, 3, 7, 9], 37⟩, ⟨17902632784463, 3, [0, 1, 7, 9], 39⟩, ⟨17902632785423, 3, [1, 4, 7, 9], 43⟩, ⟨17902632788535, 3, [0, 4, 7, 9], 40⟩, ⟨17902632788631, 3, [3, 4, 6, 7], 30⟩, ⟨17902632792599, 3, [0, 4, 9], 35⟩,
  ⟨17902632856087, 3, [0, 3, 4, 9], 39⟩, ⟨17902632911639, 3, [0, 3, 7, 9], 17⟩, ⟨17902632913431, 3, [0, 3, 7, 9], 27⟩, ⟨17902632915471, 3, [1, 5, 7, 9], 43⟩, ⟨17902632915479, 3, [0, 3, 7, 9], 29⟩, ⟨17902632919575, 3, [0, 4, 7, 9], 40⟩,
  ⟨17902632977207, 3, [0, 1, 5, 9], 32⟩, ⟨17902632981271, 3, [0, 4, 7, 9], 33⟩, ⟨17902633042487, 3, [0, 5, 7, 9], 33⟩, ⟨17902633042711, 3, [0, 5, 7, 9], 29⟩, ⟨17902633173527, 3, [0, 5, 7, 9], 27⟩, ⟨17902633304631, 3, [0, 5, 7, 9], 33⟩,
  ⟨17902633435671, 3, [0, 5, 7, 9], 27⟩, ⟨17902649688599, 3, [0, 7, 9], 26⟩, ⟨17906927747639, 3, [0, 5, 9], 17⟩, ⟨17918739038871, 3, [0, 3, 5, 7], 27⟩, ⟨17919812649527, 3, [0, 5, 7, 9], 35⟩, ⟨17919812780567, 3, [0, 5, 7, 9], 27⟩,
  ⟨22299605680791, 3, [0, 3, 5, 7], 27⟩, ⟨22300679291415, 3, [5, 7, 8, 9], 29⟩, ⟨26698725802647, 3, [7, 8, 9], 19⟩, ⟨17902632911767, 3, [0, 3, 5, 9], 31⟩, ⟨17902632913559, 3, [0, 3, 7, 9], 33⟩, ⟨17902632913687, 3, [0, 3, 7, 9], 35⟩,
  ⟨17902633435927, 3, [0, 5, 7, 9], 29⟩, ⟨17902633697815, 3, [0, 5, 7, 9], 33⟩, ⟨17902649688599, 3, [0, 5, 9], 30⟩, ⟨17906927878935, 3, [0, 3, 7, 9], 27⟩, ⟨26701946962455, 3, [0, 2, 5, 8], 22⟩
]

private theorem localIndexSound302 : checkSeedIndex localPlan302 localIndex302 = true :=
  index_of_summary_map localPlan302 (by decide +kernel)

private def localTags302 : Array Nat :=
  #[
  1724076483106929646393377957452219438838469925161074698, 4022860717232131899340382847367440085295850725666455571, 3735507572653608766953699514518031225693644015457468459, 397114032272785010024388288848891997955630383399608844328,
  1819864762099046724948111463389506532680461986006241329, 4118643150060188369397556847851211903877053527262560280, 3831295851486814638705421835869206447183284762186743855, 394623629098089831115672179389718890636139420682881204265,
  394432087524668644546478261787302053442478456881003696232, 1819864762097626364784643439009217757809433681765011500, 398071818510164831642901075344091182815589417092784914456, 393570124643589966571121811302724084247930709688133685304,
  1245159935487556992208201855644548569641500328043085837, 3927078284404074068174510350563953649944489787382759442, 3256601346354360801288759919108973540529079988412678186, 401232551194358584018566384660489642169126038995873562663,
  395677180322559932557401542960209786508650870491313016882, 4405930526062884749283121129230921316283003055827582979, 393953149144977940841053543176228752445513547222779957282, 383128269901196236909932138339961720108798171513622543,
  1245159935487556992208201850657653875583639580997451822, 400466347176759768649428098844986910681702067873774374994, 4405930526064287755065990547452977783338675621620879373, 4405930526064300685505164919036639044376032517634068548,
  670475568406283484829408702771183277248632606156918787, 2298771171576629340710866920473456520443290973622173704, 772250251253705698706909165495461257879287351599239248, 766258093070200416079576055346925004157852497230430211,
  287354698073526786154925417065623589313293967289483267, 287354606081560066311760018684421282622747808174571524, 772286786698368922617985682269608615276271673860292612, 766258093070190888173302269069948490819994801903239171,
  395772964124853052682382614744960865435528108439285006339, 383128269899792550894314210888501142481506125765345288, 4405930526062884770701345903474137021200492253789159470, 4405930526062884749283121129310633884836125101038702630,
  574703368098137285558701052848416598077799383758868486, 395773015277410359263984754646955593830342661390285144071, 676504355163756014383916308492894235424639217561698312, 9488355175283908823736961906665578907505736190527733768,
  150
]

private theorem localCoverage302 :
    indexedCliqueCoverage localPlan302 localIndex302 17902632911367 34977393639423 localTags302 = true := by decide +kernel

theorem localCovered302 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902632911367 x) (upper : packedSubset x 34977393639423)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan302 localIndex302 localIndexSound302
    localCoverage302 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows302 kept (equal rfl ▸ correct) noClique

private def localKeys303 : List Nat := []

private def localRows303 : List LiftReceipt := []

private theorem alignedRows303 :
    localRows303.map (fun row => row.record.core) = localKeys303 := by rfl

private def localPlan303 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch2[2]'(by decide), batch2[3]'(by decide), batch2[7]'(by decide), batch2[18]'(by decide), batch2[19]'(by decide), batch2[20]'(by decide),
  batch2[21]'(by decide), batch2[26]'(by decide), batch2[42]'(by decide), batch7[13]'(by decide), batch8[17]'(by decide), batch13[63]'(by decide),
  batch14[2]'(by decide), batch14[3]'(by decide), batch14[4]'(by decide), batch14[7]'(by decide), batch14[10]'(by decide), batch14[15]'(by decide),
  batch14[45]'(by decide), batch41[10]'(by decide), batch41[25]'(by decide), batch41[27]'(by decide), batch41[28]'(by decide), batch41[30]'(by decide),
  batch41[33]'(by decide), batch42[21]'(by decide), batch51[46]'(by decide), batch51[49]'(by decide), batch51[54]'(by decide), batch51[55]'(by decide),
  batch51[56]'(by decide), batch51[57]'(by decide), batch51[58]'(by decide), batch51[59]'(by decide), batch52[26]'(by decide), batch52[33]'(by decide)
]
  ears := #[]
  accepted := localKeys303.contains
  exactCore := true

private def localIndex303 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901559038647, 3, [0, 3, 5, 9], 35⟩, ⟨17901559038671, 3, [1, 2, 5, 9], 33⟩, ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559040591, 3, [1, 4, 9], 33⟩, ⟨17901559040599, 3, [0, 2, 3, 9], 39⟩, ⟨17901559040655, 3, [4, 5, 9], 33⟩,
  ⟨17901559040783, 3, [4, 5, 9], 33⟩, ⟨17901559042647, 3, [0, 2, 3, 9], 39⟩, ⟨17901559071383, 3, [0, 3, 5, 7], 25⟩, ⟨17901575848471, 3, [0, 2, 5, 9], 26⟩, ⟨17901592625687, 2, [0, 2, 3, 5, 9], 24⟩, ⟨17902632780319, 3, [1, 2, 5, 9], 31⟩,
  ⟨17902632780375, 3, [0, 1, 3, 5], 37⟩, ⟨17902632780431, 3, [1, 5, 7, 9], 39⟩, ⟨17902632780559, 3, [1, 5, 7, 9], 35⟩, ⟨17902632782351, 3, [7, 8, 9], 33⟩, ⟨17902632813079, 3, [0, 5, 7, 9], 25⟩, ⟨17902632977047, 3, [0, 1, 3, 5], 29⟩,
  ⟨17902649492119, 2, [3, 4, 5, 8, 9], 25⟩, ⟨17901559040919, 3, [0, 3, 4, 5], 35⟩, ⟨17901559006103, 3, [0, 3, 5, 9], 35⟩, ⟨17901559007895, 2, [0, 2, 3, 5, 9], 31⟩, ⟨17901559008023, 3, [3, 5, 6, 7], 39⟩, ⟨17901559009943, 3, [0, 3, 5, 9], 33⟩,
  ⟨17901559079575, 3, [0, 4, 5, 7], 33⟩, ⟨17901559530135, 3, [0, 3, 5, 7], 33⟩, ⟨17902632784463, 3, [0, 1, 7, 9], 39⟩, ⟨17902632786455, 3, [0, 3, 4, 9], 41⟩, ⟨17902632747575, 3, [0, 1, 5, 9], 35⟩, ⟨17902632747799, 2, [0, 3, 5, 7, 9], 31⟩,
  ⟨17902632749591, 3, [0, 3, 7, 9], 33⟩, ⟨17902632817167, 3, [1, 5, 7, 9], 43⟩, ⟨17902632751639, 3, [0, 3, 7, 9], 33⟩, ⟨17902632755735, 2, [0, 2, 4, 5, 9], 29⟩, ⟨17902633009687, 3, [0, 5, 7, 9], 33⟩, ⟨17902633271831, 3, [0, 5, 7, 9], 33⟩
]

private theorem localIndexSound303 : checkSeedIndex localPlan303 localIndex303 = true :=
  index_of_summary_map localPlan303 (by decide +kernel)

private def localTags303 : Array Nat :=
  #[
  4405930526062884749282794308122010821588872357925945360, 389151210050007170582288739478381133519386578472730629, 478972085685111491454308078471341934031627975540801581, 392324879940137718386311806892343280372616551358627184653,
  4405930526062884749480101672927541592593060161785106445, 293374623227110629829676791452365805667961247423860748, 383128361356547851368865174352226521233302183224410116, 6806454364320147691636858411975798687113613291287740462,
  4405930526064280949221344848059385065962350408733425676, 394138764145610312003506772269355991366549319663829258262, 392510487633440305091490642612412955461203609263335215117, 287354606081560066618430215123216093109023985214427150,
  383128269901188750796513518005927250795440469728690180, 293367315094503109756228325065202112645747786437165102, 1053739849147463520924572665698119896967905166941356036, 511110742061
]

private theorem localCoverage303 :
    indexedCliqueCoverage localPlan303 localIndex303 17902632747527 34977393672191 localTags303 = true := by decide +kernel

theorem localCovered303 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902632747527 x) (upper : packedSubset x 34977393672191)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan303 localIndex303 localIndexSound303
    localCoverage303 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows303 kept (equal rfl ▸ correct) noClique

private def localKeys304 : List Nat := []

private def localRows304 : List LiftReceipt := []

private theorem alignedRows304 :
    localRows304.map (fun row => row.record.core) = localKeys304 := by rfl

private def localPlan304 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  
]
  ears := #[]
  accepted := localKeys304.contains
  exactCore := true

private def localIndex304 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound304 : checkSeedIndex localPlan304 localIndex304 = true :=
  index_of_summary_map localPlan304 (by decide +kernel)

private def localTags304 : Array Nat :=
  #[
  46
]

private theorem localCoverage304 :
    indexedCliqueCoverage localPlan304 localIndex304 17902641103367 34977401823783 localTags304 = true := by decide +kernel

theorem localCovered304 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902641103367 x) (upper : packedSubset x 34977401823783)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan304 localIndex304 localIndexSound304
    localCoverage304 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows304 kept (equal rfl ▸ correct) noClique

private def localKeys305 : List Nat := [17902641103383, 17902641111575, 17902641365527, 17902641627671, 17902641889815, 17902657880599, 17902674657815, 17902675182103, 17902708212247, 17902708220439, 17904788587031, 17906936070679, 17911231037975]

private def localRows305 : List LiftReceipt := [liftRows133[21]'(by decide), liftRows134[0]'(by decide), liftRows133[30]'(by decide), liftRows133[28]'(by decide), liftRows133[31]'(by decide), liftRows133[27]'(by decide), liftRows133[26]'(by decide), liftRows133[29]'(by decide), liftRows133[25]'(by decide), liftRows134[1]'(by decide), liftRows133[24]'(by decide), liftRows133[23]'(by decide), liftRows133[22]'(by decide)]

private theorem alignedRows305 :
    localRows305.map (fun row => row.record.core) = localKeys305 := by rfl

private def localPlan305 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[30]'(by decide), batch0[34]'(by decide), batch0[51]'(by decide), batch0[54]'(by decide), batch0[62]'(by decide), batch1[0]'(by decide),
  batch1[24]'(by decide), batch1[26]'(by decide), batch1[31]'(by decide), batch1[32]'(by decide), batch1[33]'(by decide), batch6[31]'(by decide),
  batch7[55]'(by decide), batch9[62]'(by decide), batch14[50]'(by decide), batch14[61]'(by decide), batch15[61]'(by decide), batch16[37]'(by decide),
  batch16[40]'(by decide), batch17[7]'(by decide), batch18[4]'(by decide), batch18[20]'(by decide), batch18[31]'(by decide), batch18[34]'(by decide),
  batch18[43]'(by decide), batch18[45]'(by decide), batch18[55]'(by decide), batch19[22]'(by decide), batch19[24]'(by decide), batch20[0]'(by decide),
  batch20[25]'(by decide), batch20[29]'(by decide), batch20[31]'(by decide), batch20[41]'(by decide), batch21[19]'(by decide), batch22[13]'(by decide),
  batch28[24]'(by decide), batch28[25]'(by decide), batch28[45]'(by decide), batch28[55]'(by decide), batch29[9]'(by decide), batch29[16]'(by decide),
  batch30[50]'(by decide), batch31[7]'(by decide), batch31[21]'(by decide), batch32[8]'(by decide), batch32[12]'(by decide), batch33[53]'(by decide),
  batch33[56]'(by decide), batch34[9]'(by decide), batch34[12]'(by decide), batch34[23]'(by decide), batch34[24]'(by decide), batch34[33]'(by decide),
  batch34[59]'(by decide), batch37[20]'(by decide), batch39[60]'(by decide), batch39[61]'(by decide), batch46[46]'(by decide), batch46[50]'(by decide),
  batch47[28]'(by decide), batch47[34]'(by decide), batch53[31]'(by decide), batch54[17]'(by decide), batch54[47]'(by decide), batch54[52]'(by decide),
  batch55[15]'(by decide), batch55[16]'(by decide), batch56[59]'(by decide), batch57[4]'(by decide), batch58[0]'(by decide), batch58[7]'(by decide),
  batch58[12]'(by decide), batch58[53]'(by decide), batch61[29]'(by decide), batch61[30]'(by decide), batch61[32]'(by decide), batch61[61]'(by decide),
  batch62[39]'(by decide), batch62[43]'(by decide), batch63[27]'(by decide), batch63[50]'(by decide), batch64[6]'(by decide), batch64[26]'(by decide),
  batch81[51]'(by decide), batch82[19]'(by decide), batch82[24]'(by decide), batch82[25]'(by decide), batch82[26]'(by decide), batch93[1]'(by decide),
  batch93[11]'(by decide)
]
  ears := #[]
  accepted := localKeys305.contains
  exactCore := true

private def localIndex305 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901592535575, 2, [0, 1, 3, 4, 6], 23⟩, ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17905853948439, 3, [0, 1, 4, 7], 22⟩, ⟨17910149431831, 3, [5, 6, 7, 9], 25⟩, ⟨17918747230743, 3, [0, 7, 8, 9], 19⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩,
  ⟨22299672592919, 2, [0, 2, 6, 7, 8], 14⟩, ⟨22300679225879, 3, [5, 7, 8, 9], 15⟩, ⟨26699799478807, 3, [0, 4, 8], 17⟩, ⟨26701946962455, 3, [0, 5, 8], 15⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17901567894039, 2, [0, 1, 3, 4, 5], 26⟩,
  ⟨17901584663063, 3, [0, 5, 8, 9], 21⟩, ⟨17901651247639, 3, [0, 6, 8, 9], 22⟩, ⟨17902649754135, 3, [0, 1, 4, 5], 21⟩, ⟨17902700347927, 2, [5, 6, 7, 8, 9], 23⟩, ⟨17903706726935, 3, [0, 1, 4], 24⟩, ⟨17903714853399, 3, [0, 4, 9], 26⟩,
  ⟨17903715369495, 3, [0, 4, 5, 9], 33⟩, ⟨17903781954071, 3, [0, 6, 8, 9], 28⟩, ⟨17905854726679, 3, [3, 4, 5, 7], 31⟩, ⟨17905862853143, 3, [0, 3, 5, 9], 33⟩, ⟨17905870979607, 2, [0, 5, 6, 7, 9], 21⟩, ⟨17905879106071, 3, [0, 5, 6, 9], 37⟩,
  ⟨17905887756823, 3, [5, 7, 8, 9], 39⟩, ⟨17905895883287, 3, [0, 5, 8, 9], 23⟩, ⟨17905929437719, 3, [0, 6, 9], 24⟩, ⟨17908001686039, 3, [4, 5, 7, 9], 31⟩, ⟨17908009812503, 3, [0, 7, 9], 23⟩, ⟨17910149177879, 3, [0, 4, 9], 24⟩,
  ⟨17910165692951, 3, [0, 1, 4, 6], 30⟩, ⟨17910165946903, 2, [0, 1, 4, 6, 7], 20⟩, ⟨17910174073367, 3, [0, 4, 8, 9], 34⟩, ⟨17910224405015, 3, [0, 6, 8, 9], 25⟩, ⟨17914452263447, 3, [0, 5, 9], 25⟩, ⟨17919829361175, 2, [0, 1, 5, 6, 7], 19⟩,
  ⟨18451323437591, 3, [0, 4, 9], 20⟩, ⟨18451323699735, 3, [0, 5, 9], 28⟩, ⟨18451356729879, 3, [0, 6, 9], 20⟩, ⟨18451390284311, 3, [0, 6, 9], 24⟩, ⟨18452388536855, 2, [0, 1, 7, 8, 9], 18⟩, ⟨18452396917271, 2, [0, 1, 7, 8, 9], 18⟩,
  ⟨19001071387159, 3, [0, 2, 5, 7], 21⟩, ⟨19001079513623, 3, [0, 5, 8, 9], 27⟩, ⟨19001095766551, 2, [0, 2, 6, 8, 9], 17⟩, ⟨19002144604695, 2, [0, 2, 5, 7, 9], 17⟩, ⟨19002152731159, 3, [0, 5, 8, 9], 35⟩, ⟨20100582498839, 3, [0, 4, 8], 21⟩,
  ⟨20100582752791, 3, [0, 5, 7], 17⟩, ⟨20100590625303, 3, [0, 6, 8, 9], 20⟩, ⟨20100590879255, 2, [0, 1, 4, 6], 16⟩, ⟨20100607394327, 3, [6, 8, 9], 21⟩, ⟨20100615782935, 3, [0, 2, 8, 9], 18⟩, ⟨20100657725975, 3, [0, 6, 8, 9], 20⟩,
  ⟨20101664358935, 3, [6, 8, 9], 25⟩, ⟨22299639562775, 3, [0, 2, 5, 7], 25⟩, ⟨26698726261271, 2, [5, 6, 7, 8, 9], 14⟩, ⟨26698759291415, 3, [5, 6, 8, 9], 17⟩, ⟨17901584409111, 2, [0, 1, 4, 5, 6], 26⟩, ⟨17901584925207, 2, [0, 4, 5, 8, 9], 26⟩,
  ⟨17901601702423, 3, [0, 5, 8, 9], 19⟩, ⟨17901618217495, 2, [0, 5, 6, 8, 9], 25⟩, ⟨17902641373719, 3, [0, 1, 4, 5], 17⟩, ⟨17902657888791, 3, [0, 4, 8, 9], 21⟩, ⟨17902674919959, 3, [0, 5, 8, 9], 16⟩, ⟨17902691435031, 3, [0, 6, 8, 9], 22⟩,
  ⟨17902741766679, 3, [5, 6, 8, 9], 17⟩, ⟨17902750155287, 2, [4, 5, 6, 8, 9], 24⟩, ⟨17903731884567, 3, [0, 4, 8, 9], 33⟩, ⟨17903765176855, 3, [0, 6, 8, 9], 34⟩, ⟨17904788849175, 3, [0, 7, 8, 9], 21⟩, ⟨17904805364247, 3, [0, 1, 3, 4], 24⟩,
  ⟨17904822141463, 3, [0, 5, 8, 9], 28⟩, ⟨17905862590999, 3, [0, 7, 9], 27⟩, ⟨17911231046167, 3, [4, 6, 7, 9], 25⟩, ⟨17911231300119, 3, [0, 7, 8, 9], 36⟩, ⟨17911264592407, 3, [0, 8, 9], 15⟩, ⟨17913378521623, 3, [0, 7, 8, 9], 36⟩,
  ⟨17918747238935, 2, [4, 5, 6, 7, 9], 20⟩, ⟨17918747492887, 3, [0, 5, 7, 9], 23⟩, ⟨17918814339607, 2, [0, 6, 7, 8, 9], 20⟩, ⟨17920894714391, 3, [0, 7, 8, 9], 31⟩, ⟨17923042198039, 3, [0, 7, 8, 9], 37⟩, ⟨17927337165335, 3, [0, 7, 8, 9], 39⟩,
  ⟨22299614659095, 3, [0, 5, 8, 9], 19⟩, ⟨22300679234071, 2, [4, 5, 7, 8, 9], 16⟩, ⟨22300679488023, 3, [5, 7, 8, 9], 19⟩, ⟨22300679750167, 3, [5, 7, 8, 9], 19⟩, ⟨22300687614487, 3, [0, 7, 8, 9], 19⟩, ⟨17902691697175, 2, [0, 5, 6, 8, 9], 26⟩,
  ⟨17902724997655, 2, [0, 4, 6, 8, 9], 25⟩
]

private theorem localIndexSound305 : checkSeedIndex localPlan305 localIndex305 = true :=
  index_of_summary_map localPlan305 (by decide +kernel)

private def localTags305 : Array Nat :=
  #[
  3831295851486814617343983044943342565509482891107762189, 3735507663350736426582018996568914247082336203729141801, 3166879760637893971092601864577710452259839130007568424, 396251931917467728875806968442094380895095619044380180514,
  393085174923636393056962282852116521848472712295080923218, 3735507572652208823696229782266413500757183019290595416, 395485733837755928227718426160333643137615486617544884264, 4118643150060188369397556847851211903877053527530606618,
  4022860717232131899340705152491637660405534874108756015, 3065036481233443287110813760941848235657782535643725867, 394719417375987801187056778089622648088557214598424559649, 4118643150060188369397556847851211903877053527262564371,
  3065036481211141861487741073413293617130789955966337071, 2394559451481666841783564393999726468381745443266564109, 397682661546234059632037323933567449399328929661363093530, 2496313578884803447272198653485099234668543355036635223,
  397592880039240388255950835160201368113560131513975046175, 3065036388862362878273985928746431109550594099451203636, 2969248110027757063384225338724594201719771158790537249, 397114019047861890699812149335127320285485102832166174752,
  2496293118062605897013492189985980611587723606356135981, 396635061649404366072488099240027702346760073043970621471, 393659840290192866805838049514435675873841201121658736676, 3256601254607680139049144342970456797265200415342202911,
  399891594211740219732656297617370066664824157947264761895, 398065775200849864827211886395784096813035141445828481027, 2394559359065967588283958584907490765502312615432753194, 90800429487839815745778331746718035379676420444096757786,
  3256601254607680160270384305120424158935402594505396309, 399795817625030216311824158108856937641450003305685581863, 394527851050166700789240597197821439388833796550293065761, 3256601254607680139049144342970379948132203799063957521,
  392420649220677580885294580403230488291861364953217237031, 17639702925312
]

private theorem localCoverage305 :
    indexedCliqueCoverage localPlan305 localIndex305 17902641103383 34977401823767 localTags305 = true := by decide +kernel

theorem localCovered305 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902641103383 x) (upper : packedSubset x 34977401823767)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan305 localIndex305 localIndexSound305
    localCoverage305 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows305 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8
end
