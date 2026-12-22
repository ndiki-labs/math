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

import all RamseyC11.EightEdgeEars.Part11Segment007


section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys534 : List Nat := []

private def localRows534 : List LiftReceipt := []

private theorem alignedRows534 :
    localRows534.map (fun row => row.record.core) = localKeys534 := by rfl

private def localPlan534 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch4[11]'(by decide), batch4[13]'(by decide), batch4[15]'(by decide), batch4[16]'(by decide), batch4[17]'(by decide), batch4[22]'(by decide),
  batch4[23]'(by decide), batch4[25]'(by decide), batch4[26]'(by decide), batch4[27]'(by decide), batch4[43]'(by decide), batch4[44]'(by decide),
  batch4[45]'(by decide), batch4[46]'(by decide), batch4[47]'(by decide), batch4[49]'(by decide), batch4[51]'(by decide), batch6[41]'(by decide),
  batch10[51]'(by decide), batch10[52]'(by decide), batch10[60]'(by decide), batch12[19]'(by decide), batch12[43]'(by decide), batch49[57]'(by decide),
  batch98[35]'(by decide)
]
  ears := #[]
  accepted := localKeys534.contains
  exactCore := true

private def localIndex534 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901563168535, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩, ⟨17901563169423, 3, [6, 8, 9], 43⟩, ⟨17901563169551, 2, [1, 6, 8, 9], 31⟩, ⟨17901563170319, 3, [4, 6, 8, 9], 38⟩, ⟨17901563171415, 3, [0, 3, 8, 9], 36⟩,
  ⟨17901563171471, 3, [6, 8, 9], 37⟩, ⟨17901563172367, 3, [4, 6, 8, 9], 36⟩, ⟨17901563172375, 3, [3, 4, 6, 8], 35⟩, ⟨17901563173391, 3, [4, 6, 8, 9], 44⟩, ⟨17901563200087, 3, [3, 5, 8, 9], 45⟩, ⟨17901563200143, 3, [1, 5, 8], 35⟩,
  ⟨17901563200151, 3, [0, 3, 5, 9], 33⟩, ⟨17901563200271, 3, [1, 5, 8, 9], 46⟩, ⟨17901563200279, 3, [0, 3, 5, 9], 53⟩, ⟨17901563201047, 2, [3, 6, 7, 8], 30⟩, ⟨17901563204111, 3, [4, 6, 8, 9], 44⟩, ⟨17901571557903, 3, [4, 6, 8, 9], 38⟩,
  ⟨17902095876751, 3, [1, 2, 7, 9], 37⟩, ⟨17902095876759, 2, [0, 3, 5, 7, 9], 30⟩, ⟨17902095880727, 3, [0, 3, 7, 9], 53⟩, ⟨17902100038223, 2, [1, 2, 6, 7, 9], 31⟩, ⟨17902104265239, 3, [5, 6, 7, 9], 39⟩, ⟨17902108459535, 3, [1, 5, 6, 8], 33⟩,
  ⟨17902100039183, 3, [1, 2, 9], 35⟩
]

private theorem localIndexSound534 : checkSeedIndex localPlan534 localIndex534 = true :=
  index_of_summary_map localPlan534 (by decide +kernel)

private def localTags534 : Array Nat :=
  #[
  293362930991004530621024930558346892677320131232858122, 383128361311942617865767797746056987567042171360903172, 383128361534949389286340187284487242389700555798609966, 670475569723400831045479129450050299928779657249947694,
  772253172316815528240581359523712964927888625791860744, 766258092423461110639108095442289004961687793658232835, 287354697560610327153454926687229143364423205957926915, 4405930526062884749282794308122011929545329925845549060,
  394138764145610311982254699806179091931893307019849961494, 393276735403873249499427805401751602504182695440345665538, 392420640359720382121043833847217624704797890573146198017, 4405930526064278907475220353843256009429400854831956039,
  287354606081592754635034545003448475268432490701983758, 383128269901184327037474499210810157236584674981969924, 4405930526062884749282794308122010821614785579515707438, 393755640260393839767665113841656214817157393366298136591,
  393276735403873249499427805401764900429944039329333710859, 394048916871890389033049577563579335137760735703467233301, 4405930526064278226848178949663911151137820035344891975, 392318925690832068984211426441507421353194208736494161920,
  383128269899824558709964293077650411169472507676135430, 393755640260393839767664788842789074075458773496151474222, 392516428638532686829205821554841100277360948569199284228, 392420640359720382121043833842273117956140078494988369923,
  6892969897974602610616828166147
]

private theorem localCoverage534 :
    indexedCliqueCoverage localPlan534 localIndex534 17902376894983 34977137623039 localTags534 = true := by decide +kernel

theorem localCovered534 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902376894983 x) (upper : packedSubset x 34977137623039)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan534 localIndex534 localIndexSound534
    localCoverage534 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows534 kept (equal rfl ▸ correct) noClique

private def localKeys535 : List Nat := []

private def localRows535 : List LiftReceipt := []

private theorem alignedRows535 :
    localRows535.map (fun row => row.record.core) = localKeys535 := by rfl

private def localPlan535 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch4[11]'(by decide), batch4[13]'(by decide), batch4[15]'(by decide), batch4[16]'(by decide), batch4[17]'(by decide), batch4[22]'(by decide),
  batch4[23]'(by decide), batch4[27]'(by decide), batch4[43]'(by decide), batch4[44]'(by decide), batch4[46]'(by decide), batch4[47]'(by decide),
  batch4[49]'(by decide), batch4[51]'(by decide), batch5[4]'(by decide), batch6[41]'(by decide), batch10[51]'(by decide), batch10[52]'(by decide),
  batch10[60]'(by decide), batch11[13]'(by decide), batch12[43]'(by decide), batch12[45]'(by decide)
]
  ears := #[]
  accepted := localKeys535.contains
  exactCore := true

private def localIndex535 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901563168535, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩, ⟨17901563169423, 3, [6, 8, 9], 43⟩, ⟨17901563169551, 2, [1, 6, 8, 9], 31⟩, ⟨17901563170319, 3, [4, 6, 8, 9], 38⟩, ⟨17901563171415, 3, [0, 3, 8, 9], 36⟩,
  ⟨17901563171471, 3, [6, 8, 9], 37⟩, ⟨17901563173391, 3, [4, 6, 8, 9], 44⟩, ⟨17901563200087, 3, [3, 5, 8, 9], 45⟩, ⟨17901563200143, 3, [1, 5, 8], 35⟩, ⟨17901563200271, 3, [1, 5, 8, 9], 46⟩, ⟨17901563200279, 3, [0, 3, 5, 9], 53⟩,
  ⟨17901563201047, 2, [3, 6, 7, 8], 30⟩, ⟨17901563204111, 3, [4, 6, 8, 9], 44⟩, ⟨17901563298383, 3, [1, 8, 9], 35⟩, ⟨17901571557903, 3, [4, 6, 8, 9], 38⟩, ⟨17902095876751, 3, [1, 2, 7, 9], 37⟩, ⟨17902095876759, 2, [0, 3, 5, 7, 9], 30⟩,
  ⟨17902095880727, 3, [0, 3, 7, 9], 53⟩, ⟨17902095974991, 3, [1, 2, 7, 9], 37⟩, ⟨17902104265239, 3, [5, 6, 7, 9], 39⟩, ⟨17902104363535, 3, [5, 6, 7, 9], 39⟩
]

private theorem localIndexSound535 : checkSeedIndex localPlan535 localIndex535 = true :=
  index_of_summary_map localPlan535 (by decide +kernel)

private def localTags535 : Array Nat :=
  #[
  293360007943128378418127276905610023565984096355811338, 383128361267342828880541156155302867893938169374965764, 383128361378843492331891983416810287731947157425160238, 670475569723402532446929140425297961544755810547531822,
  772248787745001299936234879040980846908552538533068808, 766258092423460089792007332626898614837302548400177155, 287354697493708091557863057262621933206245900311330819, 4405930526062884749282794308122011929545329925845549060,
  393947202203002075874959906427781676506482120742052761620, 393085173461265013392133012023357813800890120828944060418, 392420637436717107459237997439847959235338363113862008833, 4405930526064278226900101918249259427423124998637092935,
  287354606081592754635034386547123446739757303614083083, 383128269901185007617785231663341566871391027506053124, 4405930526062884749282794308122010821614785583810871342, 393468297346481485606722923536381044302435867000256663564,
  393085173461265013392133012023367485004532853051536642064, 393857352006278878263948947777812254279783510113805078547, 293335162236887791480272829131168100573463053463781447, 383128361111235911078992189472235523110392107910430724,
  383128361088933804750993882576845950187518423486955566, 2748592750610756927534
]

private theorem localCoverage535 :
    indexedCliqueCoverage localPlan535 localIndex535 17902377026055 34977137754111 localTags535 = true := by decide +kernel

theorem localCovered535 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902377026055 x) (upper : packedSubset x 34977137754111)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan535 localIndex535 localIndexSound535
    localCoverage535 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows535 kept (equal rfl ▸ correct) noClique

private def localKeys536 : List Nat := []

private def localRows536 : List LiftReceipt := []

private theorem alignedRows536 :
    localRows536.map (fun row => row.record.core) = localKeys536 := by rfl

private def localPlan536 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch2[7]'(by decide), batch2[19]'(by decide), batch2[26]'(by decide), batch4[11]'(by decide), batch4[13]'(by decide), batch4[15]'(by decide),
  batch4[16]'(by decide), batch4[23]'(by decide), batch4[25]'(by decide), batch4[26]'(by decide), batch4[27]'(by decide), batch4[43]'(by decide),
  batch4[44]'(by decide), batch4[46]'(by decide), batch4[47]'(by decide), batch4[49]'(by decide), batch4[51]'(by decide), batch4[57]'(by decide),
  batch4[59]'(by decide), batch4[61]'(by decide), batch4[63]'(by decide), batch10[52]'(by decide), batch10[60]'(by decide), batch12[43]'(by decide),
  batch12[44]'(by decide)
]
  ears := #[]
  accepted := localKeys536.contains
  exactCore := true

private def localIndex536 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559040599, 3, [0, 2, 3, 9], 39⟩, ⟨17901559042647, 3, [0, 2, 3, 9], 39⟩, ⟨17901563168535, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩, ⟨17901563169423, 3, [6, 8, 9], 43⟩,
  ⟨17901563169551, 2, [1, 6, 8, 9], 31⟩, ⟨17901563171471, 3, [6, 8, 9], 37⟩, ⟨17901563172367, 3, [4, 6, 8, 9], 36⟩, ⟨17901563172375, 3, [3, 4, 6, 8], 35⟩, ⟨17901563173391, 3, [4, 6, 8, 9], 44⟩, ⟨17901563200087, 3, [3, 5, 8, 9], 45⟩,
  ⟨17901563200143, 3, [1, 5, 8], 35⟩, ⟨17901563200271, 3, [1, 5, 8, 9], 46⟩, ⟨17901563200279, 3, [0, 3, 5, 9], 53⟩, ⟨17901563201047, 2, [3, 6, 7, 8], 30⟩, ⟨17901563204111, 3, [4, 6, 8, 9], 44⟩, ⟨17901563232847, 3, [1, 8, 9], 43⟩,
  ⟨17901563232911, 3, [5, 8, 9], 43⟩, ⟨17901563233807, 3, [1, 8, 9], 35⟩, ⟨17901563234831, 2, [4, 5, 6, 9], 31⟩, ⟨17902095876759, 2, [0, 3, 5, 7, 9], 30⟩, ⟨17902095880727, 3, [0, 3, 7, 9], 53⟩, ⟨17902104265239, 3, [5, 6, 7, 9], 39⟩,
  ⟨17902104297999, 3, [5, 6, 7, 9], 43⟩
]

private theorem localIndexSound536 : checkSeedIndex localPlan536 localIndex536 = true :=
  index_of_summary_map localPlan536 (by decide +kernel)

private def localTags536 : Array Nat :=
  #[
  394623621699236382656671894341704437234044977935555362833, 293346854450693145490394066883726964990819361498595331, 293354161735872348019678853892457695134979649293910020, 574789686165321357467815844619221189026003842184904708,
  393570017861376348088424592084723958546904653441459027975, 676463432002873489175675448206942029323811906197323784, 772253172004605095461152635542212577069418237936205832, 383128269899792550894309531518673992837474517095022595,
  4405930526062884770545575096242191850000474886928531502, 4405930526062884749283118752401685388466421948458799125, 392414706662136187016601559479846231653111958292490620929, 383128361289645275490906383989155901885840146525786116,
  766258003220477275113157079532486930306260553952002094, 287354697404503409351905960004161577220792732153544707, 383128269899792550894309531446064638238419678542036996, 4405930526062884770581920302742147986492474827954126894,
  4405930526062884749283119386213687318565361775889485839, 393372516375177367553075527084868637521252708585751777291, 383128361245039361423075165506059441470646810527076369, 4405930526064278226884525027673654944537551127873519662,
  287354608179227335587943704102248680614360604000194563, 19490305692468788992650171514884
]

private theorem localCoverage536 :
    indexedCliqueCoverage localPlan536 localIndex536 17902376960519 34977137819647 localTags536 = true := by decide +kernel

theorem localCovered536 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902376960519 x) (upper : packedSubset x 34977137819647)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan536 localIndex536 localIndexSound536
    localCoverage536 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows536 kept (equal rfl ▸ correct) noClique

private def localKeys537 : List Nat := []

private def localRows537 : List LiftReceipt := []

private theorem alignedRows537 :
    localRows537.map (fun row => row.record.core) = localKeys537 := by rfl

private def localPlan537 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  
]
  ears := #[]
  accepted := localKeys537.contains
  exactCore := true

private def localIndex537 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound537 : checkSeedIndex localPlan537 localIndex537 = true :=
  index_of_summary_map localPlan537 (by decide +kernel)

private def localTags537 : Array Nat :=
  #[
  1868313722902
]

private theorem localCoverage537 :
    indexedCliqueCoverage localPlan537 localIndex537 17902366376455 34977139916799 localTags537 = true := by decide +kernel

theorem localCovered537 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17902366376455 x) (upper : packedSubset x 34977139916799)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan537 localIndex537 localIndexSound537
    localCoverage537 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows537 kept (equal rfl ▸ correct) noClique

private def localKeys538 : List Nat := []

private def localRows538 : List LiftReceipt := []

private theorem alignedRows538 :
    localRows538.map (fun row => row.record.core) = localKeys538 := by rfl

private def localPlan538 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  
]
  ears := #[]
  accepted := localKeys538.contains
  exactCore := true

private def localIndex538 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound538 : checkSeedIndex localPlan538 localIndex538 = true :=
  index_of_summary_map localPlan538 (by decide +kernel)

private def localTags538 : Array Nat :=
  #[
  311
]

private theorem localCoverage538 :
    indexedCliqueCoverage localPlan538 localIndex538 17903438021127 34978213658623 localTags538 = true := by decide +kernel

theorem localCovered538 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17903438021127 x) (upper : packedSubset x 34978213658623)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan538 localIndex538 localIndexSound538
    localCoverage538 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows538 kept (equal rfl ▸ correct) noClique

private def localKeys539 : List Nat := []

private def localRows539 : List LiftReceipt := []

private theorem alignedRows539 :
    localRows539.map (fun row => row.record.core) = localKeys539 := by rfl

private def localPlan539 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  
]
  ears := #[]
  accepted := localKeys539.contains
  exactCore := true

private def localIndex539 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound539 : checkSeedIndex localPlan539 localIndex539 = true :=
  index_of_summary_map localPlan539 (by decide +kernel)

private def localTags539 : Array Nat :=
  #[
  45
]

private theorem localCoverage539 :
    indexedCliqueCoverage localPlan539 localIndex539 17764120019463 34840774705151 localTags539 = true := by decide +kernel

theorem localCovered539 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 17764120019463 x) (upper : packedSubset x 34840774705151)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan539 localIndex539 localIndexSound539
    localCoverage539 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows539 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8

namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys540 : List Nat := []

private def localRows540 : List LiftReceipt := []

private theorem alignedRows540 :
    localRows540.map (fun row => row.record.core) = localKeys540 := by rfl

private def localPlan540 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  
]
  ears := #[]
  accepted := localKeys540.contains
  exactCore := true

private def localIndex540 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound540 : checkSeedIndex localPlan540 localIndex540 = true :=
  index_of_summary_map localPlan540 (by decide +kernel)

private def localTags540 : Array Nat :=
  #[
  46
]

private theorem localCoverage540 :
    indexedCliqueCoverage localPlan540 localIndex540 18038997926407 35113758646791 localTags540 = true := by decide +kernel

theorem localCovered540 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18038997926407 x) (upper : packedSubset x 35113758646791)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan540 localIndex540 localIndexSound540
    localCoverage540 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows540 kept (equal rfl ▸ correct) noClique

private def localKeys541 : List Nat := [18038997926439, 18039031480871, 18039065035303, 18039098589735, 18041145410087, 18041178964519, 18043292893735, 18045440377383, 18047587861031, 18047621415463, 18047654969895, 18049735344679, 18049768899111, 18056177795623, 18064767730215, 18588753740327, 18588787294759, 18588820849191, 18590901223975, 18593048707623, 18597343674919, 18605933609511, 19138509554215, 19138543108647, 19140657037863, 19140690592295, 19142804521511, 19144952005159, 19147099488807, 19147133043239, 19149246972455, 19149280526887, 19688265368103, 19690412851751, 20238021181991, 20238088290855, 20246611116583, 20246678225447, 20255201051175, 20787776995879, 21337532809767, 22437044437543, 22437077991975, 22439191921191, 22439225475623, 22445634372135, 22445667926567, 22447781855783, 22447815410215, 22454224306727, 22462814241319, 22986800251431, 23536556065319, 23536589619751, 23538703548967, 23538737103399, 23545145999911, 23545179554343, 23547293483559, 23547327037991, 24636067693095, 24644657627687, 26835090948647, 26835124503079, 26835158057511, 26852270817831, 27384846762535, 27402026631719, 27934602576423, 28484358390311, 29034114204199, 29051294073383]

private def localRows541 : List LiftReceipt := [liftRows165[24]'(by decide), liftRows167[13]'(by decide), liftRows167[7]'(by decide), liftRows167[31]'(by decide), liftRows166[27]'(by decide), liftRows167[23]'(by decide), liftRows166[24]'(by decide), liftRows167[5]'(by decide), liftRows166[15]'(by decide), liftRows167[19]'(by decide), liftRows167[11]'(by decide), liftRows167[1]'(by decide), liftRows167[27]'(by decide), liftRows166[8]'(by decide), liftRows166[22]'(by decide), liftRows166[2]'(by decide), liftRows167[18]'(by decide), liftRows167[10]'(by decide), liftRows166[31]'(by decide), liftRows166[26]'(by decide), liftRows166[21]'(by decide), liftRows166[13]'(by decide), liftRows165[30]'(by decide), liftRows167[16]'(by decide), liftRows166[29]'(by decide), liftRows167[25]'(by decide), liftRows166[25]'(by decide), liftRows167[6]'(by decide), liftRows166[19]'(by decide), liftRows167[21]'(by decide), liftRows167[3]'(by decide), liftRows167[29]'(by decide), liftRows166[6]'(by decide), liftRows167[0]'(by decide), liftRows165[27]'(by decide), liftRows167[9]'(by decide), liftRows166[17]'(by decide), liftRows167[12]'(by decide), liftRows166[11]'(by decide), liftRows166[5]'(by decide), liftRows166[1]'(by decide), liftRows165[26]'(by decide), liftRows167[15]'(by decide), liftRows166[28]'(by decide), liftRows167[24]'(by decide), liftRows166[16]'(by decide), liftRows167[20]'(by decide), liftRows167[2]'(by decide), liftRows167[28]'(by decide), liftRows166[10]'(by decide), liftRows166[23]'(by decide), liftRows166[4]'(by decide), liftRows166[0]'(by decide), liftRows167[17]'(by decide), liftRows166[30]'(by decide), liftRows167[26]'(by decide), liftRows166[20]'(by decide), liftRows167[22]'(by decide), liftRows167[4]'(by decide), liftRows167[30]'(by decide), liftRows165[29]'(by decide), liftRows166[18]'(by decide), liftRows165[25]'(by decide), liftRows167[14]'(by decide), liftRows167[8]'(by decide), liftRows166[9]'(by decide), liftRows166[3]'(by decide), liftRows166[14]'(by decide), liftRows165[31]'(by decide), liftRows166[7]'(by decide), liftRows165[28]'(by decide), liftRows166[12]'(by decide)]

private theorem alignedRows541 :
    localRows541.map (fun row => row.record.core) = localKeys541 := by rfl

private def localPlan541 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch26[22]'(by decide), batch26[38]'(by decide), batch26[40]'(by decide), batch27[0]'(by decide), batch27[20]'(by decide), batch27[21]'(by decide),
  batch27[25]'(by decide), batch27[27]'(by decide), batch33[4]'(by decide), batch33[12]'(by decide), batch36[5]'(by decide), batch36[10]'(by decide),
  batch36[12]'(by decide), batch38[16]'(by decide), batch38[20]'(by decide), batch40[25]'(by decide), batch40[27]'(by decide), batch40[29]'(by decide),
  batch41[1]'(by decide), batch70[52]'(by decide), batch71[16]'(by decide), batch72[20]'(by decide), batch72[26]'(by decide), batch74[22]'(by decide),
  batch74[44]'(by decide), batch74[54]'(by decide), batch74[62]'(by decide), batch74[63]'(by decide), batch75[2]'(by decide), batch75[13]'(by decide),
  batch75[15]'(by decide), batch77[26]'(by decide), batch77[55]'(by decide), batch77[56]'(by decide), batch78[22]'(by decide), batch78[24]'(by decide),
  batch78[27]'(by decide), batch78[28]'(by decide), batch80[7]'(by decide), batch80[19]'(by decide), batch80[23]'(by decide), batch80[25]'(by decide),
  batch80[50]'(by decide), batch80[52]'(by decide), batch83[53]'(by decide), batch84[0]'(by decide), batch84[25]'(by decide), batch84[28]'(by decide),
  batch84[30]'(by decide), batch84[31]'(by decide), batch84[47]'(by decide), batch85[6]'(by decide), batch85[8]'(by decide), batch85[16]'(by decide),
  batch87[16]'(by decide), batch87[47]'(by decide), batch87[49]'(by decide), batch88[11]'(by decide), batch88[33]'(by decide), batch88[36]'(by decide),
  batch88[38]'(by decide), batch96[54]'(by decide)
]
  ears := #[]
  accepted := localKeys541.contains
  exactCore := true

private def localIndex541 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨18041212518951, 3, [0, 6, 7], 26⟩, ⟨18043326448167, 3, [0, 5, 8, 9], 21⟩, ⟨18043360002599, 3, [0, 3, 6], 24⟩, ⟨18051882828327, 3, [0, 6, 7, 9], 21⟩, ⟨17781333443111, 3, [5, 7, 8, 9], 25⟩, ⟨18056244904487, 2, [0, 6, 7, 8, 9], 19⟩,
  ⟨18058325279271, 3, [0, 7, 8, 9], 15⟩, ⟨18060472762919, 3, [0, 7, 8, 9], 19⟩, ⟨19138576663079, 3, [0, 6, 8], 15⟩, ⟨19155689423399, 3, [0, 7, 8, 9], 17⟩, ⟨19963176829479, 3, [0, 1, 8, 9], 18⟩, ⟨20240168665639, 3, [0, 4, 9], 19⟩,
  ⟨20242316149287, 3, [1, 6, 7], 18⟩, ⟨22162233639463, 2, [0, 1, 6, 7, 8], 15⟩, ⟨22441339404839, 3, [0, 5, 7], 15⟩, ⟨26562360525351, 3, [0, 4, 8], 17⟩, ⟨26564508008999, 3, [0, 5, 8], 15⟩, ⟨26568802976295, 2, [0, 1, 6, 8, 9], 14⟩,
  ⟨31233137459751, 3, [0, 1, 7, 8], 17⟩, ⟨18045473931815, 3, [0, 7, 8, 9], 23⟩, ⟨18047688524327, 3, [0, 3, 6], 24⟩, ⟨18062620246567, 3, [0, 7, 9], 23⟩, ⟨18066915213863, 3, [0, 7, 9], 23⟩, ⟨18313976496679, 3, [0, 6, 8], 24⟩,
  ⟨18590934778407, 3, [1, 6, 9], 22⟩, ⟨18595196191271, 3, [1, 3, 7], 20⟩, ⟨18597377229351, 3, [1, 3, 6], 19⟩, ⟨18322532876839, 3, [0, 6, 8], 19⟩, ⟨18599491158567, 3, [1, 6, 7], 17⟩, ⟨18608081093159, 3, [1, 7, 8], 17⟩,
  ⟨18339645637159, 3, [0, 4, 7], 26⟩, ⟨19138610217511, 3, [0, 6, 8], 24⟩, ⟨18872288690727, 3, [0, 3, 6], 26⟩, ⟨19155689423399, 3, [0, 3, 7, 8], 19⟩, ⟨19688298922535, 3, [1, 5, 8], 17⟩, ⟨19413454570023, 3, [0, 6, 8], 26⟩,
  ⟨19692560335399, 3, [1, 3, 7, 8], 29⟩, ⟨19421977395751, 3, [0, 3, 6], 18⟩, ⟨20263790985767, 2, [0, 1, 6, 7, 9], 17⟩, ⟨20512966197799, 3, [0, 6, 8], 24⟩, ⟨20521489023527, 3, [0, 4, 6], 18⟩, ⟨20530078958119, 3, [0, 4, 7], 27⟩,
  ⟨21071244837415, 3, [0, 3, 6], 18⟩, ⟨21887288623655, 3, [1, 3, 4, 8], 19⟩, ⟨22441339404839, 3, [0, 5, 8, 9], 31⟩, ⟨22181493883431, 3, [0, 2, 5, 7], 21⟩, ⟨22711955898919, 3, [0, 7, 8], 18⟩, ⟨22714069828135, 3, [0, 4, 7], 18⟩,
  ⟨22995390186023, 3, [1, 7, 8], 17⟩, ⟨23003980120615, 2, [0, 1, 7, 8, 9], 16⟩, ⟨24086311879207, 3, [1, 7, 8], 22⟩, ⟨24653247562279, 2, [0, 1, 7, 8, 9], 16⟩, ⟨24910945600039, 3, [0, 4, 8], 17⟩, ⟨25735579320871, 3, [1, 7, 8], 21⟩,
  ⟨26835191611943, 3, [0, 1, 8, 9], 16⟩, ⟨27110002410023, 3, [0, 1, 6, 8], 21⟩, ⟨27384913871399, 3, [6, 7, 8], 15⟩, ⟨27934636130855, 3, [0, 3, 8], 15⟩, ⟨28759303406119, 3, [0, 1, 6, 8], 17⟩, ⟨29308992111143, 3, [0, 6, 8], 15⟩,
  ⟨29858747925031, 3, [0, 6, 8], 15⟩, ⟨19696855302695, 3, [1, 6, 7], 26⟩
]

private theorem localIndexSound541 : checkSeedIndex localPlan541 localIndex541 = true :=
  index_of_summary_map localPlan541 (by decide +kernel)

private def localTags541 : Array Nat :=
  #[
  4501768496800599000376152045404177440928872420400037913, 3933032442252969190865512780607329410417944694297919535, 397401323942638701472268037292861293483914824185830637610, 4501768496801984970492967422703973910074509343999983656,
  3927078284405470948646638970551997679532260968879099963, 397203756689802672684882344973489873629034715568738598954, 3735507663997458037354658880194838714635853842335928329, 4501768496801984630210600506681002829252984136587083816,
  393947203665374840829335742214212653578583773910932328465, 3831295942898965386023532004293824200911234184763674666, 3166802300872706749198313961055682301629789434293125161, 4022860807952948677652880625932102072238498321361469474,
  396539230894829596429712743431642296959458851827884163115, 4118643150060188369397556847851211905022111243372335116, 4124590000356293305425589593198120275363280216839356463, 3933022303086744476395151803299312446637107570004656175,
  396634997251005836767763186379149565872707192812879937578, 4022860717232131899340707370847546747926707724863213579, 393755641722765219432494381902354473806648178830581104683, 3256601345729929046481274527324904341671498152363884587,
  4118643150061572319077756734668941373105298761815949351, 3735507572652208823696227801494649765224211561279586351, 393570082167470704664566332921475042594766099474243190824, 4022860717233516869966336661940119807691311796904919081,
  4022860717232131899340705152488010753808504808818016299, 392803789181497727741841587356364096689655562890296361003, 4118643150060188369397556847851211903877053527529361410, 4124651383425061203348154147959885488770723357693771823,
  3933020841562820011588379814011482547065736818999820335, 4124592923359567967231425995651009284411112779865002018, 393282679331991219957742015189100532793729401196142198831, 4501768496800599000376152045404177440928889884004061210,
  4501768587542333254907036262212425513735355370413166607, 393755641722765219432494059676494782117450686949143220239, 393947203665374840148771008372335726651832606177306279979, 4022860717232131899340382847367440086446819407696498699,
  5986402096361825442445975587296759264607825348722731
]

private theorem localCoverage541 :
    indexedCliqueCoverage localPlan541 localIndex541 18038997926439 35113741074983 localTags541 = true := by decide +kernel

theorem localCovered541 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18038997926439 x) (upper : packedSubset x 35113741074983)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan541 localIndex541 localIndexSound541
    localCoverage541 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows541 kept (equal rfl ▸ correct) noClique

private def localKeys542 : List Nat := [18039014703655, 18041162187303, 18588770517543, 18590918001191, 20238037959207, 26835107725863]

private def localRows542 : List LiftReceipt := [liftRows168[0]'(by decide), liftRows168[4]'(by decide), liftRows168[3]'(by decide), liftRows168[5]'(by decide), liftRows168[2]'(by decide), liftRows168[1]'(by decide)]

private theorem alignedRows542 :
    localRows542.map (fun row => row.record.core) = localKeys542 := by rfl

private def localPlan542 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch24[55]'(by decide), batch25[9]'(by decide), batch26[36]'(by decide), batch26[56]'(by decide), batch27[18]'(by decide), batch33[1]'(by decide),
  batch36[10]'(by decide), batch38[14]'(by decide), batch40[25]'(by decide), batch69[49]'(by decide), batch77[41]'(by decide), batch78[20]'(by decide),
  batch80[17]'(by decide), batch80[49]'(by decide), batch87[46]'(by decide), batch88[31]'(by decide)
]
  ears := #[]
  accepted := localKeys542.contains
  exactCore := true

private def localIndex542 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨18039048258087, 3, [5, 6, 8], 19⟩, ⟨18039081812519, 3, [0, 6, 8], 24⟩, ⟨18043309670951, 3, [5, 6, 9], 24⟩, ⟨18047604638247, 3, [4, 7, 8], 21⟩, ⟨18056194572839, 2, [0, 4, 7, 8, 9], 19⟩, ⟨19138526331431, 3, [0, 8, 9], 15⟩,
  ⟨20240168665639, 3, [0, 4, 9], 19⟩, ⟨22437061214759, 3, [1, 4, 8], 17⟩, ⟨26562360525351, 3, [0, 4, 8], 17⟩, ⟨18041195741735, 3, [1, 6, 9], 24⟩, ⟨18865795908135, 3, [0, 6, 8], 19⟩, ⟨19413404238375, 3, [0, 6, 8], 19⟩,
  ⟨20512915866151, 3, [0, 4, 8], 17⟩, ⟨21062671680039, 3, [0, 1, 8], 24⟩, ⟨27109985632807, 3, [0, 4, 8], 15⟩, ⟨28759253074471, 3, [0, 6, 8], 15⟩
]

private theorem localIndexSound542 : checkSeedIndex localPlan542 localIndex542 = true :=
  index_of_summary_map localPlan542 (by decide +kernel)

private def localTags542 : Array Nat :=
  #[
  4501768496800599000376152045404177440928872420400037913, 393570007721294421483073091061081477095973244043839078447, 392516411190921656093080128980548686606023757991378485288, 392899540922232499044558803554048912312653246340364566560,
  392612193623861214247383831597610933336285990853599039498, 393186876528526542010471258584906854879273620212138708994, 4097
]

private theorem localCoverage542 :
    indexedCliqueCoverage localPlan542 localIndex542 18039014703655 35113757852199 localTags542 = true := by decide +kernel

theorem localCovered542 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18039014703655 x) (upper : packedSubset x 35113757852199)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan542 localIndex542 localIndexSound542
    localCoverage542 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows542 kept (equal rfl ▸ correct) noClique

private def localKeys543 : List Nat := [18038998450727, 18039032005159, 18043293418023, 18056178319911, 18588754264615, 19138510078503, 22437044961831, 22454224831015, 26835091472935, 26835125027367]

private def localRows543 : List LiftReceipt := [liftRows168[6]'(by decide), liftRows168[14]'(by decide), liftRows168[13]'(by decide), liftRows168[11]'(by decide), liftRows168[10]'(by decide), liftRows168[9]'(by decide), liftRows168[8]'(by decide), liftRows168[12]'(by decide), liftRows168[7]'(by decide), liftRows168[15]'(by decide)]

private theorem alignedRows543 :
    localRows543.map (fun row => row.record.core) = localKeys543 := by rfl

private def localPlan543 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch24[37]'(by decide), batch25[6]'(by decide), batch26[19]'(by decide), batch26[53]'(by decide), batch27[20]'(by decide), batch36[3]'(by decide),
  batch36[12]'(by decide), batch40[27]'(by decide), batch41[1]'(by decide), batch70[30]'(by decide), batch72[16]'(by decide), batch74[13]'(by decide),
  batch74[51]'(by decide), batch75[9]'(by decide), batch77[17]'(by decide), batch77[46]'(by decide), batch77[56]'(by decide), batch78[17]'(by decide),
  batch83[36]'(by decide), batch83[53]'(by decide), batch84[24]'(by decide), batch84[42]'(by decide), batch87[27]'(by decide), batch87[44]'(by decide),
  batch88[10]'(by decide)
]
  ears := #[]
  accepted := localKeys543.contains
  exactCore := true

private def localIndex543 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨18039015227943, 3, [0, 5, 8], 26⟩, ⟨18039065559591, 3, [3, 4, 5, 6], 30⟩, ⟨18041145934375, 3, [0, 4, 5, 9], 23⟩, ⟨17772710478375, 3, [5, 6, 7, 9], 25⟩, ⟨17781333443111, 3, [5, 7, 8, 9], 25⟩, ⟨19963143799335, 3, [0, 5, 7], 17⟩,
  ⟨20242316149287, 3, [1, 6, 7], 18⟩, ⟨26564508008999, 3, [0, 5, 8], 15⟩, ⟨31233137459751, 3, [0, 1, 7, 8], 17⟩, ⟨18043326972455, 3, [0, 5, 8, 9], 31⟩, ⟨18060473287207, 3, [0, 7, 8, 9], 25⟩, ⟨18313909912103, 3, [0, 5, 8], 26⟩,
  ⟨18318171324967, 3, [0, 5, 9], 23⟩, ⟨18605934133799, 2, [0, 1, 7, 8, 9], 19⟩, ⟨19138543632935, 3, [0, 3, 5, 8], 35⟩, ⟨19142805045799, 3, [0, 3, 5], 15⟩, ⟨19155689423399, 3, [0, 3, 7, 8], 19⟩, ⟨19688265892391, 3, [0, 3, 4, 5], 19⟩,
  ⟨22162200609319, 3, [0, 1, 5, 7], 25⟩, ⟨22441339404839, 3, [0, 5, 8, 9], 31⟩, ⟨22711922868775, 3, [0, 5, 7, 8], 21⟩, ⟨23261678682663, 3, [0, 1, 5, 7], 17⟩, ⟨26577393435175, 2, [0, 1, 7, 8, 9], 15⟩, ⟨27384847286823, 2, [0, 1, 3, 4, 5], 15⟩,
  ⟨27934603100711, 2, [0, 1, 3, 5, 8], 15⟩
]

private theorem localIndexSound543 : checkSeedIndex localPlan543 localIndex543 = true :=
  index_of_summary_map localPlan543 (by decide +kernel)

private def localTags543 : Array Nat :=
  #[
  4118643150060188369397556847851211903877053527262560280, 394336280246847979843045965214501836916787009814950510639, 3831295942452938572024693471946888529334178506802204677, 392612206777509754356423783116883632553510413215979929641,
  3933013533452496903159849765719608330307958585902104609, 2496293117505062766408593352048701350956648655020032042, 394042984636766776914517931533677977784646109690836549663, 1393817848073075336234335613018268351991813
]

private theorem localCoverage543 :
    indexedCliqueCoverage localPlan543 localIndex543 18038998450727 35113758376487 localTags543 = true := by decide +kernel

theorem localCovered543 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18038998450727 x) (upper : packedSubset x 35113758376487)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan543 localIndex543 localIndexSound543
    localCoverage543 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows543 kept (equal rfl ▸ correct) noClique

private def localKeys544 : List Nat := [18038998188583, 18038998712871, 18039031743015, 18041145672231, 18041179226663, 18047588123175, 18047621677607, 18049735606823, 18049769161255, 18056178057767, 18056178582055, 18588754002471, 19138509816359, 19138543370791, 19140657300007, 19140690854439, 19147099750951, 19147133305383, 19149247234599, 19149280789031, 22437044699687, 22437078254119, 22439192183335, 22439225737767, 22445634634279, 22445668188711, 22447782117927, 22447815672359, 22986800513575, 23536556327463, 23536589881895, 23538703811111, 23538737365543, 23545146262055, 23545179816487, 23547293745703, 23547327300135, 26835091210791]

private def localRows544 : List LiftReceipt := [liftRows168[16]'(by decide), liftRows169[20]'(by decide), liftRows169[4]'(by decide), liftRows168[28]'(by decide), liftRows169[12]'(by decide), liftRows168[24]'(by decide), liftRows169[8]'(by decide), liftRows169[0]'(by decide), liftRows169[16]'(by decide), liftRows168[23]'(by decide), liftRows169[21]'(by decide), liftRows168[21]'(by decide), liftRows168[19]'(by decide), liftRows169[6]'(by decide), liftRows168[30]'(by decide), liftRows169[14]'(by decide), liftRows168[26]'(by decide), liftRows169[10]'(by decide), liftRows169[2]'(by decide), liftRows169[18]'(by decide), liftRows168[18]'(by decide), liftRows169[5]'(by decide), liftRows168[29]'(by decide), liftRows169[13]'(by decide), liftRows168[25]'(by decide), liftRows169[9]'(by decide), liftRows169[1]'(by decide), liftRows169[17]'(by decide), liftRows168[22]'(by decide), liftRows168[20]'(by decide), liftRows169[7]'(by decide), liftRows168[31]'(by decide), liftRows169[15]'(by decide), liftRows168[27]'(by decide), liftRows169[11]'(by decide), liftRows169[3]'(by decide), liftRows169[19]'(by decide), liftRows168[17]'(by decide)]

private theorem alignedRows544 :
    localRows544.map (fun row => row.record.core) = localKeys544 := by rfl

private def localPlan544 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch24[35]'(by decide), batch24[37]'(by decide), batch25[5]'(by decide), batch26[19]'(by decide), batch26[32]'(by decide), batch26[53]'(by decide),
  batch26[56]'(by decide), batch27[18]'(by decide), batch27[20]'(by decide), batch36[1]'(by decide), batch38[14]'(by decide), batch40[25]'(by decide),
  batch40[29]'(by decide), batch41[1]'(by decide), batch67[3]'(by decide), batch67[9]'(by decide), batch69[45]'(by decide), batch72[6]'(by decide),
  batch72[25]'(by decide), batch74[1]'(by decide), batch74[7]'(by decide), batch74[12]'(by decide), batch74[42]'(by decide), batch74[61]'(by decide),
  batch75[8]'(by decide), batch77[4]'(by decide), batch77[12]'(by decide), batch77[56]'(by decide), batch78[15]'(by decide), batch83[29]'(by decide),
  batch83[61]'(by decide), batch87[6]'(by decide), batch87[12]'(by decide), batch87[26]'(by decide), batch87[42]'(by decide), batch88[8]'(by decide),
  batch96[48]'(by decide)
]
  ears := #[]
  accepted := localKeys544.contains
  exactCore := true

private def localIndex544 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨18039014965799, 3, [0, 4, 8], 15⟩, ⟨18039015227943, 3, [0, 5, 8], 26⟩, ⟨17764187390503, 2, [0, 2, 4, 5, 6], 23⟩, ⟨18041145934375, 3, [0, 4, 5, 9], 23⟩, ⟨18043293155879, 3, [0, 7, 8, 9], 35⟩, ⟨17772710478375, 3, [5, 6, 7, 9], 25⟩,
  ⟨18047604638247, 3, [4, 7, 8], 21⟩, ⟨18056194572839, 2, [0, 4, 7, 8, 9], 19⟩, ⟨17781333443111, 3, [5, 7, 8, 9], 25⟩, ⟨20238021444135, 3, [1, 4, 8], 21⟩, ⟨22437061214759, 3, [1, 4, 8], 17⟩, ⟨26562360525351, 3, [0, 4, 8], 17⟩,
  ⟨26568802976295, 2, [0, 1, 6, 8, 9], 14⟩, ⟨31233137459751, 3, [0, 1, 7, 8], 17⟩, ⟨18039032267303, 3, [0, 2, 3, 5], 35⟩, ⟨18039048520231, 3, [0, 5, 6, 8], 35⟩, ⟨18041162449447, 3, [1, 4, 7], 24⟩, ⟨18058325541415, 3, [0, 7, 8, 9], 21⟩,
  ⟨17789890085415, 3, [0, 2, 5, 7], 25⟩, ⟨18588754526759, 2, [0, 1, 3, 4, 5], 19⟩, ⟨18588770779687, 3, [1, 4, 8], 22⟩, ⟨18588787556903, 3, [1, 5, 8], 17⟩, ⟨18590901486119, 3, [1, 4, 7], 22⟩, ⟨18322466030119, 3, [2, 4, 7], 19⟩,
  ⟨18331055964711, 3, [0, 4, 5, 7], 21⟩, ⟨18863632433703, 3, [0, 1, 5, 7], 21⟩, ⟨18863648686631, 2, [0, 1, 8, 9], 18⟩, ⟨19155689423399, 3, [0, 3, 7, 8], 19⟩, ⟨19413387723303, 3, [1, 7, 8], 19⟩, ⟨22437045223975, 3, [0, 5, 7, 8], 19⟩,
  ⟨22454224568871, 3, [0, 5, 7, 8], 19⟩, ⟨26835091735079, 3, [4, 5, 7, 8], 16⟩, ⟨26835124765223, 3, [0, 5, 8], 19⟩, ⟨26577393173031, 2, [0, 1, 7, 8, 9], 15⟩, ⟨27384847024679, 3, [0, 1, 4, 8], 21⟩, ⟨27659724931623, 3, [4, 7, 8], 16⟩,
  ⟨18322466030119, 3, [0, 4, 7], 22⟩
]

private theorem localIndexSound544 : checkSeedIndex localPlan544 localIndex544 = true :=
  index_of_summary_map localPlan544 (by decide +kernel)

private def localTags544 : Array Nat :=
  #[
  4022860717232131899340382847367440085295850725666455571, 395671261148847580505442315527833617406003680833126203435, 4501768587966047413679118101901529156452599132287074347, 393186917451240030446231377884929140715907438616555098125,
  4501768587475431019311444392787743353309840422125178907, 394527820357494983599164828312047960734960209216714379276, 393372517837548747217904472919707204820401225880488382482, 393372517837550130465757160553400506854476867787258003499,
  4124584154349743981813916773542012986712994900105105417, 393186891053178915249548873700328265922566948739072327727, 3927078284404074068174510350563953651090954874080268310, 4501768496800599021483161233985401028034698212251729962,
  3262551119029289928820985058324675139191322189536890912, 3933019379301560825081129767112907560134075449902366759, 3070983329968498781505827926342269903349555111498809386, 393372517837550130465757160553400506853332654535001374753,
  393091124787388984552956074232303915791356337230652706825, 393186891053178915249548873700328265922566931279763669026, 392707980441439491587898009397693570585252487275783782441, 392318919845650659802296338162863906979298907415396290562,
  2394559450322005292505037381755563110705667607158657034, 395288137263631108290852406703645091299924649782951215130, 395102538247792385588545566148961297784252905980162543645, 1394158197939855428397021687859960398549001
]

private theorem localCoverage544 :
    indexedCliqueCoverage localPlan544 localIndex544 18038998188583 35113758638631 localTags544 = true := by decide +kernel

theorem localCovered544 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18038998188583 x) (upper : packedSubset x 35113758638631)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan544 localIndex544 localIndexSound544
    localCoverage544 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows544 kept (equal rfl ▸ correct) noClique

private def localKeys545 : List Nat := [18038997934631, 18038998458919, 18039065043495, 18041145418279, 18047587869223, 18056177803815, 18588753748519, 18588754272807, 18590901232167, 20238021190183, 22437044445735, 26835090956839, 26835158065703, 27384846770727]

private def localRows545 : List LiftReceipt := [liftRows169[22]'(by decide), liftRows170[2]'(by decide), liftRows170[0]'(by decide), liftRows169[30]'(by decide), liftRows169[29]'(by decide), liftRows169[28]'(by decide), liftRows169[26]'(by decide), liftRows170[3]'(by decide), liftRows169[31]'(by decide), liftRows169[25]'(by decide), liftRows169[24]'(by decide), liftRows169[23]'(by decide), liftRows170[1]'(by decide), liftRows169[27]'(by decide)]

private theorem alignedRows545 :
    localRows545.map (fun row => row.record.core) = localKeys545 := by rfl

private def localPlan545 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch23[35]'(by decide), batch24[28]'(by decide), batch24[37]'(by decide), batch24[46]'(by decide), batch25[5]'(by decide), batch25[6]'(by decide),
  batch26[19]'(by decide), batch26[22]'(by decide), batch26[28]'(by decide), batch26[53]'(by decide), batch27[21]'(by decide), batch32[58]'(by decide),
  batch36[3]'(by decide), batch36[10]'(by decide), batch38[16]'(by decide), batch40[25]'(by decide), batch40[29]'(by decide), batch41[1]'(by decide),
  batch66[41]'(by decide), batch69[40]'(by decide), batch71[14]'(by decide), batch71[33]'(by decide), batch71[51]'(by decide), batch72[5]'(by decide),
  batch72[23]'(by decide), batch74[19]'(by decide), batch74[59]'(by decide), batch75[5]'(by decide), batch76[56]'(by decide), batch79[38]'(by decide),
  batch79[58]'(by decide), batch80[2]'(by decide), batch80[13]'(by decide), batch83[27]'(by decide), batch83[51]'(by decide), batch83[56]'(by decide),
  batch83[59]'(by decide), batch84[23]'(by decide), batch85[1]'(by decide), batch87[4]'(by decide), batch87[25]'(by decide), batch88[28]'(by decide),
  batch97[7]'(by decide)
]
  ears := #[]
  accepted := localKeys545.contains
  exactCore := true

private def localIndex545 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨18038998196775, 3, [0, 1, 4, 5], 22⟩, ⟨18039014711847, 3, [0, 4, 8], 24⟩, ⟨18039015227943, 3, [0, 5, 8], 26⟩, ⟨17764153582119, 2, [0, 2, 3, 4, 6], 24⟩, ⟨17764187390503, 2, [0, 2, 4, 5, 6], 23⟩, ⟨18039065559591, 3, [3, 4, 5, 6], 30⟩,
  ⟨18041145934375, 3, [0, 4, 5, 9], 23⟩, ⟨18041212518951, 3, [0, 6, 7], 26⟩, ⟨17768414994983, 3, [0, 2, 4, 7], 22⟩, ⟨17772710478375, 3, [5, 6, 7, 9], 25⟩, ⟨18056244904487, 2, [0, 6, 7, 8, 9], 19⟩, ⟨18863631655463, 3, [0, 4, 8], 17⟩,
  ⟨19963143799335, 3, [0, 5, 7], 17⟩, ⟨20240168665639, 3, [0, 4, 9], 19⟩, ⟨22162233639463, 2, [0, 1, 6, 7, 8], 15⟩, ⟨26562360525351, 3, [0, 4, 8], 17⟩, ⟨26568802976295, 2, [0, 1, 6, 8, 9], 14⟩, ⟨31233137459751, 3, [0, 1, 7, 8], 17⟩,
  ⟨18039014973991, 2, [0, 2, 4, 5, 6], 26⟩, ⟨17766267773479, 3, [0, 2, 4], 24⟩, ⟨18047654978087, 3, [0, 1, 3, 4], 17⟩, ⟨18049735352871, 3, [0, 6, 7], 21⟩, ⟨17781300421159, 2, [0, 2, 3, 4, 5], 20⟩, ⟨18058325287463, 2, [0, 1, 4, 7, 9], 20⟩,
  ⟨18064767738407, 3, [0, 4, 6, 7], 22⟩, ⟨18588820857383, 3, [0, 1, 4], 19⟩, ⟨18322465776167, 3, [0, 2, 4, 6], 21⟩, ⟨18605933617703, 2, [0, 1, 7, 8, 9], 19⟩, ⟨19138509562407, 3, [1, 3, 4, 8], 22⟩, ⟨20238088299047, 3, [0, 1, 4, 6], 21⟩,
  ⟨20246611124775, 3, [0, 1, 4, 6], 21⟩, ⟨20255201059367, 2, [0, 1, 4, 6, 7], 17⟩, ⟨20512899097127, 3, [0, 4, 8], 15⟩, ⟨22162167063079, 2, [0, 2, 3, 4, 5], 16⟩, ⟨22164314022439, 3, [4, 7, 8], 16⟩, ⟨22445634380327, 3, [0, 4, 7, 8], 21⟩,
  ⟨22454224314919, 3, [0, 4, 7, 8], 22⟩, ⟨22986800259623, 3, [0, 1, 7, 8], 22⟩, ⟨24361189794343, 3, [0, 1, 7, 8], 16⟩, ⟨26560213574183, 2, [0, 4, 5, 8], 15⟩, ⟨26577392919079, 2, [0, 4, 7, 8], 15⟩, ⟨29034114212391, 2, [0, 1, 4, 6, 8], 15⟩,
  ⟨20238021706279, 3, [0, 7, 8], 26⟩
]

private theorem localIndexSound545 : checkSeedIndex localPlan545 localIndex545 = true :=
  index_of_summary_map localPlan545 (by decide +kernel)

private def localTags545 : Array Nat :=
  #[
  3927078284404074068174510350563953649944489787382759442, 395964581604545821380401641005667894500630545202521243690, 396251911364854236263382442133147673519066878739229446155, 395006757367588204446649534036820185250370526776596893733,
  395006755906064258203771279107470693694824280396453253147, 4501768496800599000376152045404177440928889914070143002, 393570051566566550563567840850962904098035415696961310735, 4022860717232131899340382847367440086443723255967059996,
  3927078284404074089323059424281036401862082063682699307, 2304734097876414265321923380434753950044714350407389204, 4501768496800599000376152045404177440928872420400037913, 396347693888914642680495406978330365866755862404037414951,
  2490341791983227038813332751939483420293789782979776540, 13315304898832661323354149486623
]

private theorem localCoverage545 :
    indexedCliqueCoverage localPlan545 localIndex545 18038997934631 35113758646823 localTags545 = true := by decide +kernel

theorem localCovered545 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18038997934631 x) (upper : packedSubset x 35113758646823)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan545 localIndex545 localIndexSound545
    localCoverage545 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows545 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8

namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys546 : List Nat := []

private def localRows546 : List LiftReceipt := []

private theorem alignedRows546 :
    localRows546.map (fun row => row.record.core) = localKeys546 := by rfl

private def localPlan546 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  
]
  ears := #[]
  accepted := localKeys546.contains
  exactCore := true

private def localIndex546 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound546 : checkSeedIndex localPlan546 localIndex546 = true :=
  index_of_summary_map localPlan546 (by decide +kernel)

private def localTags546 : Array Nat :=
  #[
  45
]

private theorem localCoverage546 :
    indexedCliqueCoverage localPlan546 localIndex546 18038997926423 35113758646807 localTags546 = true := by decide +kernel

theorem localCovered546 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18038997926423 x) (upper : packedSubset x 35113758646807)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan546 localIndex546 localIndexSound546
    localCoverage546 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows546 kept (equal rfl ▸ correct) noClique

private def localKeys547 : List Nat := [18038997926455, 18038998450743, 18039014703671, 18039031480887, 18039065035319, 18041145410103, 18041162187319, 18041178964535, 18043292893751, 18045440377399, 18047587861047, 18047621415479, 18049735344695, 18049768899127, 18056177795639, 18056178319927, 19138509554231, 19138543108663, 19140657037879, 19140690592311, 19142804521527, 19144952005175, 19147099488823, 19147133043255, 19149246972471, 19149280526903, 20238021182007, 21337532809783, 22437044437559, 22437077991991, 22439191921207, 22439225475639, 22445634372151, 22445667926583, 22447781855799, 22447815410231, 22454224306743, 23536556065335, 23536589619767, 23538703548983, 23538737103415, 23545145999927, 23545179554359, 23547293483575, 23547327038007, 26835090948663, 26835091472951, 26835107725879, 26852270817847, 27934602576439]

private def localRows547 : List LiftReceipt := [liftRows170[4]'(by decide), liftRows171[19]'(by decide), liftRows171[16]'(by decide), liftRows171[0]'(by decide), liftRows170[31]'(by decide), liftRows170[21]'(by decide), liftRows171[18]'(by decide), liftRows171[8]'(by decide), liftRows170[19]'(by decide), liftRows170[29]'(by decide), liftRows170[15]'(by decide), liftRows171[4]'(by decide), liftRows170[25]'(by decide), liftRows171[12]'(by decide), liftRows170[12]'(by decide), liftRows171[21]'(by decide), liftRows170[8]'(by decide), liftRows171[2]'(by decide), liftRows170[23]'(by decide), liftRows171[10]'(by decide), liftRows170[20]'(by decide), liftRows170[30]'(by decide), liftRows170[17]'(by decide), liftRows171[6]'(by decide), liftRows170[27]'(by decide), liftRows171[14]'(by decide), liftRows170[7]'(by decide), liftRows170[11]'(by decide), liftRows170[6]'(by decide), liftRows171[1]'(by decide), liftRows170[22]'(by decide), liftRows171[9]'(by decide), liftRows170[16]'(by decide), liftRows171[5]'(by decide), liftRows170[26]'(by decide), liftRows171[13]'(by decide), liftRows170[14]'(by decide), liftRows170[10]'(by decide), liftRows171[3]'(by decide), liftRows170[24]'(by decide), liftRows171[11]'(by decide), liftRows170[18]'(by decide), liftRows171[7]'(by decide), liftRows170[28]'(by decide), liftRows171[15]'(by decide), liftRows170[5]'(by decide), liftRows171[20]'(by decide), liftRows171[17]'(by decide), liftRows170[13]'(by decide), liftRows170[9]'(by decide)]

private theorem alignedRows547 :
    localRows547.map (fun row => row.record.core) = localKeys547 := by rfl

private def localPlan547 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[54]'(by decide), batch1[0]'(by decide), batch1[24]'(by decide), batch1[31]'(by decide), batch1[32]'(by decide), batch1[33]'(by decide),
  batch9[24]'(by decide), batch18[23]'(by decide), batch18[48]'(by decide), batch20[20]'(by decide), batch21[10]'(by decide), batch21[50]'(by decide),
  batch24[37]'(by decide), batch24[55]'(by decide), batch25[9]'(by decide), batch26[19]'(by decide), batch26[22]'(by decide), batch27[21]'(by decide),
  batch31[10]'(by decide), batch31[28]'(by decide), batch32[46]'(by decide), batch33[56]'(by decide), batch34[24]'(by decide), batch34[27]'(by decide),
  batch35[11]'(by decide), batch35[15]'(by decide), batch35[31]'(by decide), batch35[44]'(by decide), batch35[47]'(by decide), batch36[10]'(by decide),
  batch37[6]'(by decide), batch37[57]'(by decide), batch38[36]'(by decide), batch38[39]'(by decide), batch40[4]'(by decide), batch40[48]'(by decide),
  batch40[59]'(by decide), batch59[43]'(by decide), batch64[31]'(by decide), batch67[0]'(by decide), batch67[25]'(by decide), batch69[49]'(by decide),
  batch70[13]'(by decide), batch70[26]'(by decide), batch71[11]'(by decide), batch72[3]'(by decide), batch72[11]'(by decide), batch72[21]'(by decide),
  batch73[12]'(by decide), batch73[22]'(by decide), batch73[35]'(by decide), batch77[0]'(by decide), batch79[32]'(by decide), batch82[36]'(by decide),
  batch83[26]'(by decide), batch85[9]'(by decide), batch87[9]'(by decide), batch87[13]'(by decide), batch87[60]'(by decide), batch95[1]'(by decide),
  batch96[27]'(by decide), batch97[0]'(by decide), batch98[0]'(by decide), batch98[19]'(by decide)
]
  ears := #[]
  accepted := localKeys547.contains
  exactCore := true

private def localIndex547 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17910149431831, 3, [5, 6, 7, 9], 25⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨22299672592919, 2, [0, 2, 6, 7, 8], 14⟩, ⟨26699799478807, 3, [0, 4, 8], 17⟩, ⟨26701946962455, 3, [0, 5, 8], 15⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩,
  ⟨17901626606135, 2, [0, 3, 4, 5, 6], 23⟩, ⟨17905870717495, 3, [1, 5, 6, 9], 34⟩, ⟨17905921049143, 3, [0, 6, 9], 24⟩, ⟨17910165684791, 3, [0, 1, 6, 9], 29⟩, ⟨17914443874871, 3, [0, 3, 4, 7], 21⟩, ⟨17918755619383, 3, [0, 4, 7], 26⟩,
  ⟨18039015227943, 3, [0, 5, 8], 26⟩, ⟨18039048258087, 3, [5, 6, 8], 19⟩, ⟨18039081812519, 3, [0, 6, 8], 24⟩, ⟨18041145934375, 3, [0, 4, 5, 9], 23⟩, ⟨18041212518951, 3, [0, 6, 7], 26⟩, ⟨18056244904487, 2, [0, 6, 7, 8, 9], 19⟩,
  ⟨19001087377975, 3, [0, 8, 9], 19⟩, ⟨19001137709623, 3, [0, 6, 8], 26⟩, ⟨19018250469943, 3, [0, 7, 8, 9], 23⟩, ⟨20100582752791, 3, [0, 5, 7], 17⟩, ⟨20100615782935, 3, [0, 2, 8, 9], 18⟩, ⟨20100649337399, 3, [0, 4, 6], 24⟩,
  ⟨20102746489367, 3, [0, 1, 4], 24⟩, ⟨20104877195831, 3, [3, 6, 7], 24⟩, ⟨20109172163127, 3, [4, 6, 7], 19⟩, ⟨20111319646743, 2, [0, 1, 4, 6, 7], 16⟩, ⟨20117762097719, 3, [0, 7, 9], 17⟩, ⟨20240168665639, 3, [0, 4, 9], 19⟩,
  ⟨22299622261303, 3, [1, 4, 8], 21⟩, ⟨22306047934999, 3, [5, 7, 9], 23⟩, ⟨23403412079127, 3, [3, 5, 7, 8], 31⟩, ⟨24498628739639, 3, [1, 7, 8], 15⟩, ⟨26714832388631, 2, [0, 2, 7, 8, 9], 14⟩, ⟨28896675250743, 3, [0, 8, 9], 15⟩,
  ⟨31095698506295, 3, [0, 1, 7, 8], 22⟩, ⟨17908034978359, 3, [0, 6, 7, 9], 23⟩, ⟨17929476260407, 3, [0, 4, 7, 9], 35⟩, ⟨18039032005175, 3, [0, 3, 5, 6], 35⟩, ⟨18039098589751, 3, [0, 6, 8], 24⟩, ⟨18041195741735, 3, [1, 6, 9], 24⟩,
  ⟨18043293418039, 3, [0, 3, 5, 7], 37⟩, ⟨18043326448183, 3, [0, 5, 8, 9], 25⟩, ⟨18047654969911, 3, [0, 4, 6], 24⟩, ⟨18058325279287, 3, [0, 7, 8, 9], 21⟩, ⟨18060472762935, 3, [0, 7, 8, 9], 33⟩, ⟨18064767730231, 3, [0, 7, 8, 9], 35⟩,
  ⟨18453495824951, 3, [1, 6, 9], 22⟩, ⟨18457757237815, 3, [1, 7, 8, 9], 24⟩, ⟨18468495180343, 2, [0, 1, 7, 8, 9], 19⟩, ⟨19138510078519, 3, [0, 3, 4, 5], 21⟩, ⟨20238037959223, 3, [0, 4, 8], 17⟩, ⟨22303900451383, 3, [0, 3, 5, 7], 39⟩,
  ⟨22437044961847, 3, [0, 5, 7, 8], 19⟩, ⟨25598140367415, 3, [2, 7, 8], 21⟩, ⟨26835124503095, 3, [0, 6, 8], 15⟩, ⟨26835158057527, 3, [0, 2, 8, 9], 21⟩, ⟨27797197177399, 3, [0, 6, 8], 17⟩, ⟨18039115366951, 3, [0, 6, 8], 26⟩,
  ⟨18054030311975, 3, [0, 7, 8, 9], 29⟩, ⟨20117762621975, 2, [3, 4, 5, 7, 8], 18⟩, ⟨26701946962455, 3, [0, 2, 5, 8], 22⟩, ⟨28896675250743, 3, [0, 4, 8], 24⟩
]

private theorem localIndexSound547 : checkSeedIndex localPlan547 localIndex547 = true :=
  index_of_summary_map localPlan547 (by decide +kernel)

private def localTags547 : Array Nat :=
  #[
  4022860717232131899340382847367440085295850725666455571, 395479693451398243147550934031711411001483353709018546219, 4501768496801991095575571999596316250817443115827793956, 4501768496912104768078583815011191448084846665623081023,
  392797832009724038896020092784525838876696494212718006308, 392797832009725420102178578892588360130376981074664161323, 392702051038419920842372696095328944552568045170912530458, 393282721727292582945122795238462963014117035593065631797,
  4501768587274724312524668784513921888856005168303505440, 54984306314228523330415152861426952472260841981112815619, 392606270067117183314319051672317644554526425519763886125, 395959374365088928923186974777221521296583516914276962330,
  3933042763752851102471113633360837421741702315551883297, 3160818821781027695430475695962322932513419763378749482, 54984291699659543430564999065183627837857245547991597090, 3927078284404074068174510350563953651094895540935856145,
  4501768496800599021550662915394091615292114715483504682, 4022860717232131899340704831275211242793725500773306426, 392797832009724038896020415881883228965598034073503072299, 3831295851486814617344308519156498303475470993047093291,
  4118643150061576061970586710534892683905161831870234665, 3927078284404074089276330574803169835088262546082431023, 4501768496800599021571429646755192983596853127172259882, 2969248110029156325838108760048780324083195298500513797,
  397305499126285464852667431856646794657932170773328363552, 4022860717232131899340382847367515201585872833055952914, 2496312117137853835838296945836702653777050209256144939, 397975982092385505280266095170712381503331689652056752159,
  4118643150060188369397556847851211903877053527262560280, 4501768496800599000376152046057073274575734386671419439, 6003940941132604727077353645117355904258563598848034
]

private theorem localCoverage547 :
    indexedCliqueCoverage localPlan547 localIndex547 18038997926455 35113758376503 localTags547 = true := by decide +kernel

theorem localCovered547 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18038997926455 x) (upper : packedSubset x 35113758376503)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan547 localIndex547 localIndexSound547
    localCoverage547 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows547 kept (equal rfl ▸ correct) noClique

private def localKeys548 : List Nat := [18038998188599, 18038998712887, 18039031743031, 18041145672247, 18041179226679, 18047588123191, 18047621677623, 18049735606839, 18049769161271, 19138509816375, 19138543370807, 19140657300023, 19140690854455, 19147099750967, 19147133305399, 19149247234615, 19149280789047, 22437044699703, 22437078254135, 22439192183351, 22439225737783, 22445634634295, 22445668188727, 22447782117943, 22447815672375, 23536556327479, 23536589881911, 23538703811127, 23538737365559, 23545146262071, 23545179816503, 23547293745719, 23547327300151, 26835091210807]

private def localRows548 : List LiftReceipt := [liftRows171[22]'(by decide), liftRows172[23]'(by decide), liftRows172[7]'(by decide), liftRows171[31]'(by decide), liftRows172[15]'(by decide), liftRows171[27]'(by decide), liftRows172[11]'(by decide), liftRows172[3]'(by decide), liftRows172[19]'(by decide), liftRows171[25]'(by decide), liftRows172[9]'(by decide), liftRows172[1]'(by decide), liftRows172[17]'(by decide), liftRows171[29]'(by decide), liftRows172[13]'(by decide), liftRows172[5]'(by decide), liftRows172[21]'(by decide), liftRows171[24]'(by decide), liftRows172[8]'(by decide), liftRows172[0]'(by decide), liftRows172[16]'(by decide), liftRows171[28]'(by decide), liftRows172[12]'(by decide), liftRows172[4]'(by decide), liftRows172[20]'(by decide), liftRows171[26]'(by decide), liftRows172[10]'(by decide), liftRows172[2]'(by decide), liftRows172[18]'(by decide), liftRows171[30]'(by decide), liftRows172[14]'(by decide), liftRows172[6]'(by decide), liftRows172[22]'(by decide), liftRows171[23]'(by decide)]

private theorem alignedRows548 :
    localRows548.map (fun row => row.record.core) = localKeys548 := by rfl

private def localPlan548 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[34]'(by decide), batch0[54]'(by decide), batch1[0]'(by decide), batch1[31]'(by decide), batch1[33]'(by decide), batch17[56]'(by decide),
  batch20[20]'(by decide), batch21[50]'(by decide), batch22[30]'(by decide), batch24[35]'(by decide), batch30[2]'(by decide), batch30[50]'(by decide),
  batch31[10]'(by decide), batch33[49]'(by decide), batch34[21]'(by decide), batch34[24]'(by decide), batch35[8]'(by decide), batch35[31]'(by decide),
  batch35[39]'(by decide), batch36[1]'(by decide), batch37[6]'(by decide), batch39[31]'(by decide), batch40[43]'(by decide), batch40[59]'(by decide),
  batch46[18]'(by decide), batch56[34]'(by decide), batch63[46]'(by decide), batch67[0]'(by decide), batch67[9]'(by decide), batch69[45]'(by decide),
  batch71[46]'(by decide), batch72[40]'(by decide), batch72[48]'(by decide), batch73[9]'(by decide), batch81[31]'(by decide), batch85[35]'(by decide),
  batch86[7]'(by decide), batch87[12]'(by decide), batch96[43]'(by decide)
]
  ears := #[]
  accepted := localKeys548.contains
  exactCore := true

private def localIndex548 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17910149431831, 3, [5, 6, 7, 9], 25⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨26699799478807, 3, [0, 4, 8], 17⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17905854202423, 3, [0, 5, 7, 9], 39⟩,
  ⟨17910165684791, 3, [0, 1, 6, 9], 29⟩, ⟨17918755619383, 3, [0, 4, 7], 26⟩, ⟨17927329038871, 3, [0, 1, 5, 7], 25⟩, ⟨18039014965799, 3, [0, 4, 8], 15⟩, ⟨18468494918167, 3, [0, 4, 5, 7], 21⟩, ⟨19001071387159, 3, [0, 2, 5, 7], 21⟩,
  ⟨19001087377975, 3, [0, 8, 9], 19⟩, ⟨20100582490679, 3, [1, 4, 8], 17⟩, ⟨20100599267863, 3, [4, 7, 8], 19⟩, ⟨20100615782935, 3, [0, 2, 8, 9], 18⟩, ⟨20102729974295, 2, [0, 1, 4, 8], 16⟩, ⟨20109172163127, 3, [4, 6, 7], 19⟩,
  ⟨20109172425239, 2, [0, 1, 4, 8], 16⟩, ⟨20238021444135, 3, [1, 4, 8], 21⟩, ⟨22299622261303, 3, [1, 4, 8], 21⟩, ⟨26697669034519, 3, [0, 1, 4, 5], 16⟩, ⟨27797163885079, 3, [4, 7, 8], 16⟩, ⟨31095698506295, 3, [0, 1, 7, 8], 22⟩,
  ⟨17901576536631, 2, [0, 1, 3, 4, 5], 26⟩, ⟨17903707243063, 3, [0, 4, 5, 9], 25⟩, ⟨17920886587959, 3, [0, 4, 5, 7], 23⟩, ⟨18039032005175, 3, [0, 3, 5, 6], 35⟩, ⟨18039048520231, 3, [0, 5, 6, 8], 35⟩, ⟨18041162449447, 3, [1, 4, 7], 24⟩,
  ⟨18056178057783, 3, [0, 4, 5, 7], 19⟩, ⟨18451315573303, 2, [0, 1, 3, 4, 5], 19⟩, ⟨18451331826231, 3, [1, 4, 8], 21⟩, ⟨18453462532663, 3, [1, 4, 5], 22⟩, ⟨22299606270519, 3, [0, 4, 5, 7], 19⟩, ⟨26697652781623, 3, [0, 4, 5, 8], 22⟩,
  ⟨26697685811767, 3, [0, 1, 8, 9], 17⟩, ⟨26835124765223, 3, [0, 5, 8], 19⟩, ⟨18459904983575, 3, [0, 4, 7], 22⟩
]

private theorem localIndexSound548 : checkSeedIndex localPlan548 localIndex548 = true :=
  index_of_summary_map localPlan548 (by decide +kernel)

private def localTags548 : Array Nat :=
  #[
  4022860717232131899340382847367440085295850725666455571, 394426108521894045808026158885198730509566951962274889771, 3927078284404074089323059815483321495671228974100316203, 4501768496800599021524698895800217020676022541642039338,
  3735507572652208844828876411892762376022527790814007300, 4022860808042147894234279946221825697765811325179068456, 3831295851488206053215486326816987596646846486708944939, 4118643150061574020281577481762646731286047737590186025,
  2969248200815478119022859262759472597510952075909136431, 4501768588010648904076179348184600591853401098000859168, 54984291699658164925356585901938702645606753238856437783, 392702051038421301708248815282453002341877204146668572674,
  392516462343791170704398887178068255317255149314575503377, 4124572462336645334590571144063351256448820128910413829, 393857373928825752265147750483561591587855156254910906415, 4501768587297025057723199407655457607128653530075893793,
  395485640300869219490370977010853147128407171119207944196, 3927078284404074068174510350563953649944507276757110786, 395102500339180718332737115892075300553833966891908661290, 3927078284404074068174510350563953649944489787651788800,
  393378479302660516735681180307737765396899674943092621354, 326425014035482365703395666366474
]

private theorem localCoverage548 :
    indexedCliqueCoverage localPlan548 localIndex548 18038998188599 35113758638647 localTags548 = true := by decide +kernel

theorem localCovered548 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18038998188599 x) (upper : packedSubset x 35113758638647)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan548 localIndex548 localIndexSound548
    localCoverage548 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows548 kept (equal rfl ▸ correct) noClique

private def localKeys549 : List Nat := [18038997934647, 18038998458935, 18041145418295, 18056177803831, 20238021190199, 22437044445751, 26835090956855]

private def localRows549 : List LiftReceipt := [liftRows172[24]'(by decide), liftRows172[30]'(by decide), liftRows172[29]'(by decide), liftRows172[28]'(by decide), liftRows172[27]'(by decide), liftRows172[26]'(by decide), liftRows172[25]'(by decide)]

private theorem alignedRows549 :
    localRows549.map (fun row => row.record.core) = localKeys549 := by rfl

private def localPlan549 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[30]'(by decide), batch0[34]'(by decide), batch0[51]'(by decide), batch0[54]'(by decide), batch1[31]'(by decide), batch9[24]'(by decide),
  batch15[61]'(by decide), batch17[56]'(by decide), batch18[48]'(by decide), batch21[47]'(by decide), batch23[35]'(by decide), batch24[28]'(by decide),
  batch26[22]'(by decide), batch32[46]'(by decide), batch36[10]'(by decide), batch36[58]'(by decide), batch39[12]'(by decide), batch40[2]'(by decide),
  batch40[59]'(by decide), batch46[8]'(by decide), batch56[32]'(by decide), batch61[46]'(by decide), batch63[42]'(by decide), batch67[15]'(by decide),
  batch70[13]'(by decide), batch70[57]'(by decide), batch71[11]'(by decide), batch73[34]'(by decide), batch75[31]'(by decide), batch76[10]'(by decide),
  batch76[56]'(by decide), batch80[2]'(by decide), batch83[59]'(by decide), batch88[28]'(by decide), batch93[58]'(by decide), batch94[51]'(by decide),
  batch94[63]'(by decide), batch97[7]'(by decide), batch97[40]'(by decide), batch97[46]'(by decide)
]
  ears := #[]
  accepted := localKeys549.contains
  exactCore := true

private def localIndex549 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901592535575, 2, [0, 1, 3, 4, 6], 23⟩, ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17905853948439, 3, [0, 1, 4, 7], 22⟩, ⟨17910149431831, 3, [5, 6, 7, 9], 25⟩, ⟨26699799478807, 3, [0, 4, 8], 17⟩, ⟨17901626606135, 2, [0, 3, 4, 5, 6], 23⟩,
  ⟨17903706726935, 3, [0, 1, 4], 24⟩, ⟨17905854202423, 3, [0, 5, 7, 9], 39⟩, ⟨17905921049143, 3, [0, 6, 9], 24⟩, ⟨17918739374615, 2, [0, 1, 3, 4, 5], 19⟩, ⟨18038998196775, 3, [0, 1, 4, 5], 22⟩, ⟨18039014711847, 3, [0, 4, 8], 24⟩,
  ⟨18041212518951, 3, [0, 6, 7], 26⟩, ⟨19018250469943, 3, [0, 7, 8, 9], 23⟩, ⟨20240168665639, 3, [0, 4, 9], 19⟩, ⟨22299606016535, 2, [0, 1, 3, 4, 5], 15⟩, ⟨26697652527639, 2, [0, 4, 5, 8], 14⟩, ⟨26714831872535, 2, [0, 4, 7, 8], 14⟩,
  ⟨31095698506295, 3, [0, 1, 7, 8], 22⟩, ⟨17901576020535, 2, [0, 1, 4, 5, 6], 26⟩, ⟨17903706989111, 3, [1, 4, 5], 28⟩, ⟨17912296399415, 3, [0, 1, 4, 9], 30⟩, ⟨17920886334007, 2, [0, 1, 4, 7, 9], 20⟩, ⟨18039065043511, 3, [0, 2, 3, 4], 21⟩,
  ⟨18043293418039, 3, [0, 3, 5, 7], 37⟩, ⟨18047587869239, 3, [0, 2, 3, 4], 21⟩, ⟨18047654969911, 3, [0, 4, 6], 24⟩, ⟨18468494664247, 2, [0, 1, 7, 8, 9], 19⟩, ⟨19001071133207, 2, [0, 5, 7, 8], 18⟩, ⟨19003218092567, 3, [0, 7, 8], 21⟩,
  ⟨19138509562407, 3, [1, 3, 4, 8], 22⟩, ⟨20255201059367, 2, [0, 1, 4, 6, 7], 17⟩, ⟨22454224314919, 3, [0, 4, 7, 8], 22⟩, ⟨29034114212391, 2, [0, 1, 4, 6, 8], 15⟩, ⟨17908001432087, 3, [0, 7, 9], 24⟩, ⟨18039015236135, 3, [4, 5, 8], 33⟩,
  ⟨18039081820711, 3, [0, 4, 6], 33⟩, ⟨20238021706279, 3, [0, 7, 8], 26⟩, ⟨22164314022439, 3, [2, 4, 7], 17⟩, ⟨24636067701287, 3, [0, 1, 7, 8], 21⟩
]

private theorem localIndexSound549 : checkSeedIndex localPlan549 localIndex549 = true :=
  index_of_summary_map localPlan549 (by decide +kernel)

private def localTags549 : Array Nat :=
  #[
  3927078284404074068174510350563953649944489787382759442, 396060350883836840786825692144614289608606896743741325354, 393570042797937222834650022024715967860021394472624328734, 4501768496800599000376152045404177440928889888300404763,
  394521869031929929309974130226300986891400445008284094468, 2490341791984614370199808140144059929745572537823662106, 393761582727010172873938239444932286503192497471214321695, 2298771171955714807691814297316770359296692103044403237,
  245624044031901491845838717843696508599982108573721
]

private theorem localCoverage549 :
    indexedCliqueCoverage localPlan549 localIndex549 18038997934647 35113758646839 localTags549 = true := by decide +kernel

theorem localCovered549 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18038997934647 x) (upper : packedSubset x 35113758646839)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan549 localIndex549 localIndexSound549
    localCoverage549 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows549 kept (equal rfl ▸ correct) noClique

private def localKeys550 : List Nat := [18038997926415, 18038998450703, 18039014703631, 18039031480847, 18039065035279, 18039065559567, 18041145410063, 18041162187279, 18043292893711, 18043309670927, 18045440377359, 18047587861007, 18056177795599, 18056244904463, 18058325279247, 18064767730191, 18588753740303, 18588754264591, 18588770517519, 18588820849167, 18590901223951, 18590918001167, 18593048707599, 18593065484815, 18597343674895, 18605933609487, 19138509554191, 19138510078479, 19140657037839, 19688265368079, 19690412851727, 20238021181967, 20238037959183, 20238088290831, 20246611116559, 20255201051151, 20255268160015, 20263790985743, 20787776995855, 21337532809743, 21887288623631, 22437044437519, 22445634372111, 22454224306703, 22462814241295, 22986800251407, 23003980120591, 23536556065295, 24636067693071, 24644657627663, 24653247562255, 26835090948623, 26835091472911, 26835107725839, 26835158057487, 26852270817807, 27384846762511, 27402026631695, 27934602576399, 28484358390287, 29034114204175, 29051294073359, 31233137459727, 31782893273615, 33432160715279]

private def localRows550 : List LiftReceipt := [liftRows172[31]'(by decide), liftRows174[27]'(by decide), liftRows174[19]'(by decide), liftRows174[18]'(by decide), liftRows174[12]'(by decide), liftRows174[31]'(by decide), liftRows174[6]'(by decide), liftRows174[25]'(by decide), liftRows174[4]'(by decide), liftRows174[23]'(by decide), liftRows174[11]'(by decide), liftRows173[28]'(by decide), liftRows173[19]'(by decide), liftRows174[16]'(by decide), liftRows174[10]'(by decide), liftRows174[1]'(by decide), liftRows173[11]'(by decide), liftRows174[30]'(by decide), liftRows174[22]'(by decide), liftRows174[15]'(by decide), liftRows174[8]'(by decide), liftRows174[26]'(by decide), liftRows174[5]'(by decide), liftRows174[24]'(by decide), liftRows174[0]'(by decide), liftRows173[25]'(by decide), liftRows173[7]'(by decide), liftRows174[29]'(by decide), liftRows174[7]'(by decide), liftRows173[16]'(by decide), liftRows174[9]'(by decide), liftRows173[3]'(by decide), liftRows174[21]'(by decide), liftRows174[14]'(by decide), liftRows173[30]'(by decide), liftRows173[22]'(by decide), liftRows174[17]'(by decide), liftRows174[3]'(by decide), liftRows173[15]'(by decide), liftRows173[10]'(by decide), liftRows173[18]'(by decide), liftRows173[1]'(by decide), liftRows173[29]'(by decide), liftRows173[21]'(by decide), liftRows174[2]'(by decide), liftRows173[13]'(by decide), liftRows173[27]'(by decide), liftRows173[9]'(by decide), liftRows173[5]'(by decide), liftRows173[31]'(by decide), liftRows173[24]'(by decide), liftRows173[0]'(by decide), liftRows174[28]'(by decide), liftRows174[20]'(by decide), liftRows174[13]'(by decide), liftRows173[20]'(by decide), liftRows173[12]'(by decide), liftRows173[26]'(by decide), liftRows173[8]'(by decide), liftRows173[17]'(by decide), liftRows173[4]'(by decide), liftRows173[23]'(by decide), liftRows173[2]'(by decide), liftRows173[14]'(by decide), liftRows173[6]'(by decide)]

private theorem alignedRows550 :
    localRows550.map (fun row => row.record.core) = localKeys550 := by rfl

private def localPlan550 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch20[3]'(by decide), batch24[36]'(by decide), batch24[52]'(by decide), batch24[54]'(by decide), batch25[8]'(by decide), batch25[10]'(by decide),
  batch26[18]'(by decide), batch26[20]'(by decide), batch26[21]'(by decide), batch26[33]'(by decide), batch26[37]'(by decide), batch26[39]'(by decide),
  batch26[55]'(by decide), batch26[57]'(by decide), batch26[58]'(by decide), batch26[62]'(by decide), batch26[63]'(by decide), batch27[14]'(by decide),
  batch27[17]'(by decide), batch27[19]'(by decide), batch27[26]'(by decide), batch30[21]'(by decide), batch33[0]'(by decide), batch33[2]'(by decide),
  batch33[3]'(by decide), batch33[9]'(by decide), batch33[10]'(by decide), batch33[11]'(by decide), batch34[25]'(by decide), batch36[2]'(by decide),
  batch36[9]'(by decide), batch36[11]'(by decide), batch37[22]'(by decide), batch38[11]'(by decide), batch38[13]'(by decide), batch38[15]'(by decide),
  batch38[18]'(by decide), batch38[19]'(by decide), batch40[19]'(by decide), batch40[24]'(by decide), batch40[26]'(by decide), batch40[28]'(by decide),
  batch70[51]'(by decide), batch72[14]'(by decide), batch74[20]'(by decide), batch74[53]'(by decide), batch75[10]'(by decide), batch75[12]'(by decide),
  batch75[14]'(by decide), batch77[23]'(by decide), batch77[40]'(by decide), batch77[49]'(by decide), batch77[51]'(by decide), batch77[52]'(by decide),
  batch77[57]'(by decide), batch77[59]'(by decide), batch78[16]'(by decide), batch78[19]'(by decide), batch78[21]'(by decide), batch78[23]'(by decide),
  batch78[26]'(by decide), batch78[29]'(by decide), batch80[16]'(by decide), batch80[18]'(by decide), batch80[22]'(by decide), batch80[24]'(by decide),
  batch80[48]'(by decide), batch80[51]'(by decide), batch84[29]'(by decide), batch84[43]'(by decide), batch84[46]'(by decide), batch85[7]'(by decide),
  batch85[15]'(by decide), batch87[14]'(by decide), batch87[28]'(by decide), batch87[43]'(by decide), batch87[45]'(by decide), batch87[48]'(by decide),
  batch88[9]'(by decide), batch88[30]'(by decide), batch88[32]'(by decide), batch88[35]'(by decide), batch88[37]'(by decide), batch88[60]'(by decide),
  batch97[8]'(by decide), batch98[7]'(by decide), batch98[20]'(by decide)
]
  ears := #[]
  accepted := localKeys550.contains
  exactCore := true

private def localIndex550 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17910149431823, 3, [5, 6, 7, 9], 25⟩, ⟨18039015227919, 3, [2, 5, 8], 26⟩, ⟨18039032005135, 3, [0, 1, 2, 3], 30⟩, ⟨18039048258063, 3, [2, 6, 8], 24⟩, ⟨18039081812495, 3, [2, 6, 8], 24⟩, ⟨18039098589711, 3, [1, 2, 8, 9], 30⟩,
  ⟨18041145934351, 3, [2, 5, 7], 26⟩, ⟨18041178964495, 3, [2, 6, 9], 21⟩, ⟨18041212518927, 3, [2, 4, 6], 26⟩, ⟨18043293417999, 3, [2, 3, 5], 24⟩, ⟨18043326448143, 3, [2, 3, 5], 24⟩, ⟨18043360002575, 3, [2, 6, 9], 21⟩,
  ⟨18047604638223, 2, [0, 1, 2, 3, 4], 20⟩, ⟨18047621415439, 3, [2, 3, 6], 19⟩, ⟨18047654969871, 2, [1, 2, 6, 8, 9], 20⟩, ⟨18049735344655, 3, [2, 4, 7], 21⟩, ⟨18051882828303, 3, [2, 7, 9], 21⟩, ⟨18056178319887, 2, [1, 2, 7, 8, 9], 19⟩,
  ⟨18056194572815, 2, [1, 2, 8, 9], 19⟩, ⟨17918772396559, 3, [5, 7, 8, 9], 25⟩, ⟨18060472762895, 3, [2, 7, 9], 19⟩, ⟨18588787294735, 3, [0, 2, 8], 14⟩, ⟨19138526331407, 3, [2, 6, 8], 15⟩, ⟨19138543108623, 3, [2, 3, 8], 15⟩,
  ⟨19138576663055, 3, [2, 6, 8], 15⟩, ⟨19142804521487, 3, [2, 3, 5], 15⟩, ⟨19147099488783, 3, [2, 3, 8], 17⟩, ⟨19155689423375, 3, [2, 5, 7], 15⟩, ⟨20100615782927, 3, [1, 2, 8, 9], 18⟩, ⟨20100582752783, 3, [1, 5, 7], 17⟩,
  ⟨20240168665615, 3, [2, 4, 8], 19⟩, ⟨20242316149263, 3, [2, 3, 7], 21⟩, ⟨22299672592911, 2, [1, 2, 6, 7, 8], 15⟩, ⟨22437044961807, 3, [1, 2, 7, 8], 17⟩, ⟨22437061214735, 3, [2, 4, 8], 21⟩, ⟨22437077991951, 3, [2, 5, 8], 18⟩,
  ⟨22439191921167, 3, [2, 7, 8], 17⟩, ⟨22441339404815, 2, [1, 2, 5, 7, 8], 15⟩, ⟨26835124503055, 3, [1, 2, 8], 19⟩, ⟨26699799478799, 3, [1, 4, 8], 17⟩, ⟨26701946962447, 3, [1, 5, 8], 15⟩, ⟨26706241929743, 2, [1, 2, 6, 8, 9], 14⟩,
  ⟨18045457154575, 3, [2, 6], 25⟩, ⟨18060472762895, 3, [2, 3, 7], 24⟩, ⟨18451382419983, 3, [1, 6, 8], 26⟩, ⟨18595196191247, 3, [2, 7], 15⟩, ⟨18468561764879, 3, [1, 7, 8], 21⟩, ⟨18608081093135, 3, [0, 2, 7], 23⟩,
  ⟨18477084590607, 3, [1, 4, 7], 26⟩, ⟨19138577187343, 3, [2, 6, 8], 24⟩, ⟨19003234861583, 3, [1, 6, 8], 19⟩, ⟨19005382345231, 2, [1, 2, 5, 6, 9], 18⟩, ⟨19144952005135, 3, [2, 3, 7], 17⟩, ⟨19147099488783, 3, [2, 3, 6], 21⟩,
  ⟨19018317578767, 3, [1, 3, 7], 26⟩, ⟨19157836907023, 3, [2, 7, 9], 19⟩, ⟨19688265892367, 3, [0, 2, 3, 8], 15⟩, ⟨19550843191823, 3, [1, 6, 8], 19⟩, ⟨19688298922511, 3, [2, 5, 8], 21⟩, ⟨19550893523471, 3, [1, 6, 8], 26⟩,
  ⟨19692560335375, 3, [2, 3, 7], 17⟩, ⟨19568006283791, 3, [1, 5, 7], 19⟩, ⟨20650354819599, 3, [1, 4, 8], 17⟩, ⟨20650405151247, 3, [1, 6, 8], 24⟩, ⟨20658927976975, 3, [1, 4, 6], 18⟩, ⟨20667517911567, 3, [1, 4, 7], 27⟩,
  ⟨21200110633487, 3, [1, 2, 8], 24⟩, ⟨21217273725455, 3, [1, 5, 7], 19⟩, ⟨22995390185999, 3, [2, 4, 7], 21⟩, ⟨23416296981007, 3, [1, 2, 7, 9], 17⟩, ⟨24086311879183, 3, [2, 5, 8], 17⟩, ⟨25048384553487, 3, [1, 4, 8], 17⟩,
  ⟨25735579320847, 3, [2, 5, 8], 17⟩, ⟨26835158581775, 3, [1, 2, 9], 19⟩, ⟨26714898973199, 2, [1, 6, 7, 8], 15⟩, ⟨27384847286799, 2, [1, 2, 3, 4, 5], 15⟩, ⟨27247424586255, 3, [1, 4, 8], 15⟩, ⟨27384913871375, 3, [1, 2, 9], 15⟩,
  ⟨27934603100687, 2, [1, 2, 3, 5, 8], 15⟩, ⟨28896692027919, 3, [1, 6, 8], 15⟩, ⟨28896742359567, 3, [1, 2, 6, 8], 17⟩, ⟨29446431064591, 3, [1, 6, 8], 15⟩, ⟨29996186878479, 3, [1, 6, 8], 15⟩, ⟨32195210134031, 3, [1, 5, 8], 15⟩,
  ⟨20238021706255, 2, [1, 2, 5, 7, 8], 18⟩, ⟨26701946962447, 3, [1, 2, 5, 8], 22⟩, ⟨29446431064591, 3, [1, 4, 8], 23⟩
]

private theorem localIndexSound550 : checkSeedIndex localPlan550 localIndex550 = true :=
  index_of_summary_map localPlan550 (by decide +kernel)

private def localTags550 : Array Nat :=
  #[
  4022860717232131899340382847367440085295850725666455571, 4501768496912104768078583815018445132130866592828293163, 4501768496802007088846817283704099029423992408933728303, 4022869486398062462344575083589566610206727601845178450,
  4118643242050764695354484841187915771142505732382851115, 4501768496912104768078583815011191448084862093147635759, 398933771253839054009288133185230379858689442262914040816, 398167579042010850052884068423551880085218927313334833219,
  4028847028094745876516522305962821208446850352185540642, 4501768496800599000376475538951946078355621255983333419, 4124627999398863908901462884086994476361854309112221737, 3735507572653608086170632663773001738667648635978186799,
  395868777249104001646960700356550390096037501285970804776, 395294142573815689555262319695650743610832199205320658975, 396054385034064052720031580217220245891734019344310472724, 4022860717233522654652346243084106140006859027525799972,
  395198326617770138029435401319022207501289404122935525419, 393761628125084577820839337835284250410851494823952121895, 3933050071372553733143566921277364276005909946400112673, 396438667981134262762374131674826961269547933276382826548,
  4501774342829449409473914780316249477146173626132664335, 4118643241204722347864828506361992809959034855749193760, 397976014245979068308265667501995561486458361907193581592, 399406719029708184618911708812264243232998558018086371367,
  3735507572652208823695905105173012872668630279087591456, 395677212383492490877844493521752588652465623649407795240, 3262567196216329390146991932752086476084384758594277404, 3160818821779622307883594864321583717561531050268758029,
  4501768496801990415010838474627203585612836782677098530, 4501768496800599000376478708070059264886647598207864911, 4022860717232131899340382852295097045262797178121883724, 400460309714053483187811827925243727565291505269338996779,
  4022860717232131899340382847367515293822126648425648162, 396054385034064052720031580222185379718121271585881915435, 2969248110027757084568792005574068499505239672397631522, 395102541170795661611486062616172723355329292252987064352,
  4501768496800599000376475776626838344305617518847459369, 392324869711120409720847831145062565581029923920522842187, 4501768496800599000376152045404177440928872420667166729, 5987863597994392418186948161652964090837956395274313
]

private theorem localCoverage550 :
    indexedCliqueCoverage localPlan550 localIndex550 18038997926415 35113758376463 localTags550 = true := by decide +kernel

theorem localCovered550 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18038997926415 x) (upper : packedSubset x 35113758376463)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan550 localIndex550 localIndexSound550
    localCoverage550 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows550 kept (equal rfl ▸ correct) noClique

private def localKeys551 : List Nat := [18038998188559, 18588754002447, 22437044699663, 22986800513551, 26835091210767]

private def localRows551 : List LiftReceipt := [liftRows175[0]'(by decide), liftRows175[3]'(by decide), liftRows175[2]'(by decide), liftRows175[4]'(by decide), liftRows175[1]'(by decide)]

private theorem alignedRows551 :
    localRows551.map (fun row => row.record.core) = localKeys551 := by rfl

private def localPlan551 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch9[44]'(by decide), batch23[49]'(by decide), batch24[34]'(by decide), batch24[51]'(by decide), batch26[17]'(by decide), batch26[31]'(by decide),
  batch26[52]'(by decide), batch27[13]'(by decide), batch32[62]'(by decide), batch36[0]'(by decide), batch87[41]'(by decide), batch88[57]'(by decide),
  batch96[10]'(by decide)
]
  ears := #[]
  accepted := localKeys551.contains
  exactCore := true

private def localIndex551 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626343951, 2, [0, 1, 4, 5, 6], 23⟩, ⟨18038998712847, 2, [0, 1, 2, 3, 5], 26⟩, ⟨18039014965775, 3, [2, 4, 8], 26⟩, ⟨18039031742991, 3, [2, 5, 8], 19⟩, ⟨18041145672207, 3, [2, 4, 7], 21⟩, ⟨18043293155855, 2, [1, 2, 7, 8, 9], 21⟩,
  ⟨18047588123151, 3, [2, 4, 9], 21⟩, ⟨18056178057743, 2, [1, 2, 7, 8, 9], 19⟩, ⟨19138509816335, 3, [2, 7, 8], 19⟩, ⟨20238021444111, 3, [2, 4, 8], 25⟩, ⟨27384847024655, 3, [1, 2, 4, 8], 21⟩, ⟨31233137721871, 3, [1, 2, 7, 8], 22⟩,
  ⟨18047588123151, 3, [2, 4, 7], 25⟩
]

private theorem localIndexSound551 : checkSeedIndex localPlan551 localIndex551 = true :=
  index_of_summary_map localPlan551 (by decide +kernel)

private def localTags551 : Array Nat :=
  #[
  4022860717232131899340382847367440085295850725666455571, 4118643150060188390504566120570045849786402576276586539, 392702029206393166461967322586106555154693703964226617391, 3070984791425524753791567619826373501004760257883279365,
  324602736074508789943545318604833
]

private theorem localCoverage551 :
    indexedCliqueCoverage localPlan551 localIndex551 18038998188559 35113758638607 localTags551 = true := by decide +kernel

theorem localCovered551 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18038998188559 x) (upper : packedSubset x 35113758638607)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan551 localIndex551 localIndexSound551
    localCoverage551 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows551 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8

namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys552 : List Nat := [18038997934607, 18038998196751, 18038998458895, 18041145418255, 18588753748495, 18588754010639, 18588754272783, 20238021190159]

private def localRows552 : List LiftReceipt := [liftRows175[5]'(by decide), liftRows175[11]'(by decide), liftRows175[9]'(by decide), liftRows175[8]'(by decide), liftRows175[7]'(by decide), liftRows175[12]'(by decide), liftRows175[10]'(by decide), liftRows175[6]'(by decide)]

private theorem alignedRows552 :
    localRows552.map (fun row => row.record.core) = localKeys552 := by rfl

private def localPlan552 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch8[5]'(by decide), batch9[44]'(by decide), batch17[45]'(by decide), batch20[3]'(by decide), batch23[49]'(by decide), batch24[27]'(by decide),
  batch24[63]'(by decide), batch26[18]'(by decide), batch26[47]'(by decide), batch27[9]'(by decide), batch32[57]'(by decide), batch32[62]'(by decide),
  batch36[0]'(by decide), batch36[2]'(by decide), batch36[9]'(by decide), batch38[9]'(by decide), batch40[13]'(by decide), batch69[39]'(by decide),
  batch74[41]'(by decide), batch76[57]'(by decide), batch80[12]'(by decide)
]
  ears := #[]
  accepted := localKeys552.contains
  exactCore := true

private def localIndex552 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901592535567, 2, [0, 1, 3, 4, 6], 24⟩, ⟨17901626343951, 2, [0, 1, 4, 5, 6], 23⟩, ⟨17905853948431, 3, [0, 1, 4, 7], 22⟩, ⟨17910149431823, 3, [5, 6, 7, 9], 25⟩, ⟨18038998712847, 2, [0, 1, 2, 3, 5], 26⟩, ⟨18039014711823, 3, [0, 2, 4, 6], 26⟩,
  ⟨18039065043471, 2, [0, 1, 2, 3, 4], 23⟩, ⟨18041145934351, 3, [2, 5, 7], 26⟩, ⟨18047587869199, 2, [0, 1, 2, 3, 4], 20⟩, ⟨18056177803791, 2, [1, 2, 4, 7], 19⟩, ⟨19001070608911, 3, [1, 4, 8], 17⟩, ⟨19138509816335, 3, [2, 7, 8], 19⟩,
  ⟨20238021444111, 3, [2, 4, 8], 25⟩, ⟨20100582752783, 3, [1, 5, 7], 17⟩, ⟨20240168665615, 3, [2, 4, 8], 19⟩, ⟨22437044445711, 2, [0, 1, 2, 3, 4], 15⟩, ⟨26835090956815, 2, [0, 1, 2, 3, 4], 14⟩, ⟨17903706726927, 3, [0, 1, 4], 24⟩,
  ⟨18590901232143, 3, [0, 2, 7, 8], 28⟩, ⟨19138509562383, 3, [0, 2, 4, 8], 24⟩, ⟨20787777004047, 3, [0, 2, 4, 8], 22⟩
]

private theorem localIndexSound552 : checkSeedIndex localPlan552 localIndex552 = true :=
  index_of_summary_map localPlan552 (by decide +kernel)

private def localTags552 : Array Nat :=
  #[
  3927078284404074068174510350563953649944489787382759442, 3837239869567365585774223890826980964422305247719522346, 3070980406965214932128008260957888939641539846105333801, 394144703779854983522527405182910606953057457915184676897,
  3065036388862362857053067637923090519437547344830730258, 394144702318353346191624486979225774236774438259252133921, 392516411191033162541373256472460069491166033230388854824, 3256601254607680139049144342970379948130514949198188551,
  3927078375124891867334431033658833765586715574759063591, 392420650680595858160813848560175691174586509845148139562, 17609634680832
]

private theorem localCoverage552 :
    indexedCliqueCoverage localPlan552 localIndex552 18038997934607 35113758646799 localTags552 = true := by decide +kernel

theorem localCovered552 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18038997934607 x) (upper : packedSubset x 35113758646799)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan552 localIndex552 localIndexSound552
    localCoverage552 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows552 kept (equal rfl ▸ correct) noClique

private def localKeys553 : List Nat := [18038997926447, 18041145410095, 18588753740335, 18590901223983, 19138509554223, 19688265368111]

private def localRows553 : List LiftReceipt := [liftRows175[13]'(by decide), liftRows175[17]'(by decide), liftRows175[15]'(by decide), liftRows175[18]'(by decide), liftRows175[14]'(by decide), liftRows175[16]'(by decide)]

private theorem alignedRows553 :
    localRows553.map (fun row => row.record.core) = localKeys553 := by rfl

private def localPlan553 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch22[51]'(by decide), batch23[27]'(by decide), batch23[38]'(by decide), batch24[17]'(by decide), batch24[39]'(by decide), batch24[56]'(by decide),
  batch26[23]'(by decide), batch26[42]'(by decide), batch27[1]'(by decide), batch35[56]'(by decide), batch36[9]'(by decide), batch38[4]'(by decide),
  batch40[8]'(by decide), batch69[44]'(by decide), batch77[11]'(by decide), batch77[38]'(by decide), batch79[31]'(by decide), batch80[43]'(by decide),
  batch80[52]'(by decide)
]
  ears := #[]
  accepted := localKeys553.contains
  exactCore := true

private def localIndex553 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨18038997934639, 2, [0, 1, 2, 8, 9], 28⟩, ⟨18038998188591, 2, [0, 1, 2, 8, 9], 27⟩, ⟨18038998450735, 2, [0, 1, 2, 5], 26⟩, ⟨18039014703663, 3, [2, 4, 8], 15⟩, ⟨18039031480879, 2, [0, 1, 2, 8, 9], 24⟩, ⟨18039065035311, 2, [0, 1, 2, 8, 9], 23⟩,
  ⟨18043292893743, 3, [2, 5, 9], 23⟩, ⟨18047587861039, 2, [0, 1, 2, 8, 9], 20⟩, ⟨18056177795631, 2, [0, 1, 2, 7], 19⟩, ⟨20238021181999, 3, [2, 4, 8], 15⟩, ⟨20240168665615, 3, [2, 4, 8], 19⟩, ⟨22437044437551, 2, [0, 1, 2, 8, 9], 15⟩,
  ⟨26835090948655, 2, [0, 1, 2, 8, 9], 14⟩, ⟨18041162187311, 3, [2, 4, 8, 9], 24⟩, ⟨19001087377967, 3, [1, 8, 9], 19⟩, ⟨19140657037871, 3, [2, 7, 8], 17⟩, ⟨20238037959215, 2, [0, 1, 2, 8, 9], 17⟩, ⟨21337532809775, 3, [2, 4, 8], 17⟩,
  ⟨21887288623655, 3, [1, 3, 4, 8], 19⟩
]

private theorem localIndexSound553 : checkSeedIndex localPlan553 localIndex553 = true :=
  index_of_summary_map localPlan553 (by decide +kernel)

private def localTags553 : Array Nat :=
  #[
  3831295851486814617343983044943342565509482891107762189, 4118643150061572318895703970135265678168524722067341353, 4028803273608953540534040721963430708767612704817676335, 393091118941427029914094124240164103529007406426087817259,
  393468298808852865271551869608904099144377397075624988679, 393378452995787151335736979873405453366211455358360752139, 2400516530772759961897066698662883736530317120350261258, 393857356481168723477229570788181377863203639210285137946,
  392995323355173442169223652380333975792809371796983255054, 324523506703105599197964978163718
]

private theorem localCoverage553 :
    indexedCliqueCoverage localPlan553 localIndex553 18038997926447 35113758646831 localTags553 = true := by decide +kernel

theorem localCovered553 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18038997926447 x) (upper : packedSubset x 35113758646831)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan553 localIndex553 localIndexSound553
    localCoverage553 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows553 kept (equal rfl ▸ correct) noClique

private def localKeys554 : List Nat := []

private def localRows554 : List LiftReceipt := []

private theorem alignedRows554 :
    localRows554.map (fun row => row.record.core) = localKeys554 := by rfl

private def localPlan554 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  
]
  ears := #[]
  accepted := localKeys554.contains
  exactCore := true

private def localIndex554 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound554 : checkSeedIndex localPlan554 localIndex554 = true :=
  index_of_summary_map localPlan554 (by decide +kernel)

private def localTags554 : Array Nat :=
  #[
  270585888773
]

private theorem localCoverage554 :
    indexedCliqueCoverage localPlan554 localIndex554 18038997926431 35113758646847 localTags554 = true := by decide +kernel

theorem localCovered554 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18038997926431 x) (upper : packedSubset x 35113758646847)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan554 localIndex554 localIndexSound554
    localCoverage554 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows554 kept (equal rfl ▸ correct) noClique

private def localKeys555 : List Nat := [18038997926679, 18038997926695, 18038997926711, 18038997934887, 18038998450983, 18039031481127, 18039032005415, 18039065035559, 18043292893975, 18043292893991, 18043292894007, 18043293418279, 18047587861287, 18047621415719, 18056177795879, 18056178320167, 18064767730471, 19138509554455, 19138509554471, 19138509554487, 19142804521751, 19142804521767, 20238021182247, 20238021190439, 21337532810023, 22437044437799, 22437044962087, 22454224306983, 22454224831271, 26835090948903, 26835091473191, 26835124503335, 26835125027623, 26835158057767]

private def localRows555 : List LiftReceipt := [liftRows176[14]'(by decide), liftRows175[19]'(by decide), liftRows176[18]'(by decide), liftRows176[12]'(by decide), liftRows176[4]'(by decide), liftRows176[1]'(by decide), liftRows176[10]'(by decide), liftRows175[31]'(by decide), liftRows176[16]'(by decide), liftRows175[29]'(by decide), liftRows176[20]'(by decide), liftRows176[9]'(by decide), liftRows175[27]'(by decide), liftRows176[3]'(by decide), liftRows175[25]'(by decide), liftRows176[7]'(by decide), liftRows175[28]'(by decide), liftRows176[15]'(by decide), liftRows175[23]'(by decide), liftRows176[19]'(by decide), liftRows176[17]'(by decide), liftRows175[30]'(by decide), liftRows175[22]'(by decide), liftRows176[13]'(by decide), liftRows175[24]'(by decide), liftRows175[21]'(by decide), liftRows176[6]'(by decide), liftRows175[26]'(by decide), liftRows176[8]'(by decide), liftRows175[20]'(by decide), liftRows176[5]'(by decide), liftRows176[2]'(by decide), liftRows176[11]'(by decide), liftRows176[0]'(by decide)]

private theorem alignedRows555 :
    localRows555.map (fun row => row.record.core) = localKeys555 := by rfl

private def localPlan555 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch1[2]'(by decide), batch1[32]'(by decide), batch7[26]'(by decide), batch15[20]'(by decide), batch16[4]'(by decide), batch21[12]'(by decide),
  batch22[34]'(by decide), batch22[35]'(by decide), batch22[53]'(by decide), batch22[54]'(by decide), batch23[30]'(by decide), batch23[31]'(by decide),
  batch23[32]'(by decide), batch23[40]'(by decide), batch24[20]'(by decide), batch24[21]'(by decide), batch24[37]'(by decide), batch24[42]'(by decide),
  batch24[46]'(by decide), batch24[58]'(by decide), batch25[5]'(by decide), batch25[6]'(by decide), batch26[7]'(by decide), batch26[8]'(by decide),
  batch26[28]'(by decide), batch26[32]'(by decide), batch26[40]'(by decide), batch26[44]'(by decide), batch26[53]'(by decide), batch27[0]'(by decide),
  batch27[4]'(by decide), batch27[20]'(by decide), batch27[21]'(by decide), batch30[9]'(by decide), batch30[10]'(by decide), batch35[15]'(by decide),
  batch35[58]'(by decide), batch36[3]'(by decide), batch36[5]'(by decide), batch36[12]'(by decide), batch37[46]'(by decide), batch38[7]'(by decide),
  batch38[16]'(by decide), batch40[10]'(by decide), batch40[27]'(by decide), batch40[29]'(by decide), batch41[1]'(by decide), batch64[39]'(by decide),
  batch65[19]'(by decide), batch65[26]'(by decide), batch65[33]'(by decide), batch66[40]'(by decide), batch66[49]'(by decide), batch66[61]'(by decide),
  batch67[16]'(by decide), batch67[26]'(by decide), batch70[27]'(by decide), batch70[58]'(by decide), batch71[1]'(by decide), batch71[12]'(by decide),
  batch71[16]'(by decide), batch71[40]'(by decide), batch71[47]'(by decide), batch72[12]'(by decide), batch73[47]'(by decide), batch73[62]'(by decide),
  batch74[9]'(by decide), batch74[16]'(by decide), batch74[47]'(by decide), batch74[56]'(by decide), batch75[3]'(by decide), batch76[56]'(by decide),
  batch77[2]'(by decide), batch77[15]'(by decide), batch77[20]'(by decide), batch77[53]'(by decide), batch77[56]'(by decide), batch79[36]'(by decide),
  batch79[54]'(by decide), batch80[0]'(by decide), batch83[11]'(by decide), batch83[15]'(by decide), batch83[34]'(by decide), batch83[53]'(by decide),
  batch83[55]'(by decide), batch84[41]'(by decide), batch84[62]'(by decide), batch86[59]'(by decide), batch87[23]'(by decide), batch88[4]'(by decide),
  batch88[26]'(by decide), batch94[50]'(by decide), batch96[52]'(by decide), batch97[2]'(by decide), batch97[43]'(by decide), batch98[6]'(by decide)
]
  ears := #[]
  accepted := localKeys555.contains
  exactCore := true

private def localIndex555 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨18038997926671, 3, [2, 3, 8], 26⟩, ⟨26701946962455, 3, [0, 5, 8], 15⟩, ⟨17901576274711, 3, [0, 5, 8, 9], 30⟩, ⟨17903706456887, 3, [0, 3, 4, 9], 29⟩, ⟨17903706981143, 3, [0, 5, 7, 9], 25⟩, ⟨17914443875095, 3, [0, 3, 7, 9], 27⟩,
  ⟨18038997926687, 3, [1, 2, 8], 33⟩, ⟨18038997926703, 2, [1, 2, 3, 8, 9], 29⟩, ⟨18038997934863, 2, [2, 3, 4, 8], 28⟩, ⟨18038997934871, 3, [3, 4, 6], 28⟩, ⟨17764120281871, 3, [2, 3, 5, 9], 44⟩, ⟨18038998188823, 2, [0, 2, 3, 5, 9], 27⟩,
  ⟨18038998188839, 3, [0, 1, 3, 5], 19⟩, ⟨18038998450967, 3, [0, 2, 3, 9], 23⟩, ⟨18039014703895, 2, [0, 2, 3, 6, 9], 25⟩, ⟨18039014703911, 3, [3, 4, 5, 8], 25⟩, ⟨18039015227943, 3, [0, 5, 8], 26⟩, ⟨18039031481111, 3, [0, 2, 3, 9], 23⟩,
  ⟨17764153582119, 2, [0, 2, 3, 4, 6], 24⟩, ⟨18039065035543, 3, [0, 5, 6], 24⟩, ⟨17764187390503, 2, [0, 2, 4, 5, 6], 23⟩, ⟨18039065559591, 3, [3, 4, 5, 6], 30⟩, ⟨18041145410327, 2, [0, 3, 4, 5, 9], 22⟩, ⟨18041145410343, 2, [0, 3, 4, 5, 9], 22⟩,
  ⟨17768414994983, 3, [0, 2, 4, 7], 22⟩, ⟨18043293155879, 3, [0, 7, 8, 9], 35⟩, ⟨18043360002599, 3, [0, 3, 6], 24⟩, ⟨18047587861271, 3, [0, 3, 7], 21⟩, ⟨17772710478375, 3, [5, 6, 7, 9], 25⟩, ⟨18051882828327, 3, [0, 6, 7, 9], 21⟩,
  ⟨18056177795863, 3, [0, 7, 8, 9], 23⟩, ⟨17781333443111, 3, [5, 7, 8, 9], 25⟩, ⟨18056244904487, 2, [0, 6, 7, 8, 9], 19⟩, ⟨18588753740567, 3, [1, 3, 8], 21⟩, ⟨18588753740583, 3, [1, 3, 4, 5], 17⟩, ⟨20104877195831, 3, [3, 6, 7], 24⟩,
  ⟨20238021182231, 3, [3, 4, 8], 17⟩, ⟨19963143799335, 3, [0, 5, 7], 17⟩, ⟨19963176829479, 3, [0, 1, 8, 9], 18⟩, ⟨20242316149287, 3, [1, 6, 7], 18⟩, ⟨22303900451607, 3, [0, 3, 5, 7], 33⟩, ⟨22437044437783, 3, [0, 3, 7], 15⟩,
  ⟨22162233639463, 2, [0, 1, 6, 7, 8], 15⟩, ⟨26835090948887, 2, [0, 2, 3, 8, 9], 14⟩, ⟨26564508008999, 3, [0, 5, 8], 15⟩, ⟨26568802976295, 2, [0, 1, 6, 8, 9], 14⟩, ⟨31233137459751, 3, [0, 1, 7, 8], 17⟩, ⟨18038997934871, 3, [0, 3, 4], 39⟩,
  ⟨17764120290087, 2, [3, 4, 5, 6, 7], 28⟩, ⟨18038998450999, 3, [0, 2, 3, 9], 27⟩, ⟨17764120552231, 2, [3, 4, 5, 6, 7], 27⟩, ⟨18039014703911, 3, [0, 2, 3, 6], 26⟩, ⟨18039031481143, 3, [0, 2, 3, 9], 27⟩, ⟨17764153836327, 3, [3, 5, 6, 7], 27⟩,
  ⟨18039065043751, 3, [0, 1, 3, 4], 17⟩, ⟨18039098589991, 3, [3, 4, 5, 6], 16⟩, ⟨18043326448423, 3, [0, 5, 8, 9], 25⟩, ⟨18047587869479, 3, [0, 3, 4, 6], 22⟩, ⟨17772710216487, 2, [3, 4, 5, 7, 9], 21⟩, ⟨18047654970151, 3, [3, 4, 6, 7], 17⟩,
  ⟨18047688524327, 3, [0, 3, 6], 24⟩, ⟨17781299897127, 2, [3, 4, 5, 6, 7], 20⟩, ⟨18056178058023, 3, [0, 3, 5, 7], 23⟩, ⟨18060472763175, 3, [0, 3, 5, 7], 23⟩, ⟨18588753748743, 3, [1, 3, 4, 8], 22⟩, ⟨18313876357927, 2, [0, 1, 3, 4, 5], 19⟩,
  ⟨18313909388071, 2, [0, 1, 3, 5, 6], 19⟩, ⟨18313942942503, 2, [1, 3, 4, 5, 6], 19⟩, ⟨18593048707879, 3, [1, 3, 7, 8], 31⟩, ⟨18322465768231, 2, [0, 1, 3, 4, 7], 19⟩, ⟨18331055702823, 2, [0, 2, 3, 7, 8], 19⟩, ⟨19138509562407, 3, [1, 3, 4, 8], 22⟩,
  ⟨19138510078759, 3, [0, 1, 3, 5], 27⟩, ⟨19138543108903, 3, [0, 3, 5, 8], 24⟩, ⟨19138576663335, 2, [0, 1, 3, 5, 6], 18⟩, ⟨19147099489063, 3, [0, 3, 7, 8], 28⟩, ⟨19155689423399, 3, [0, 3, 7, 8], 19⟩, ⟨20238088291111, 3, [0, 1, 3, 6], 21⟩,
  ⟨19971733209895, 3, [3, 4, 6, 7], 21⟩, ⟨20255201051431, 3, [0, 1, 3, 7], 21⟩, ⟨22437044437783, 3, [0, 2, 3, 9], 31⟩, ⟨22437044445991, 3, [0, 3, 4, 8], 22⟩, ⟨22437077992231, 3, [0, 3, 5, 8], 24⟩, ⟨22441339404839, 3, [0, 5, 8, 9], 31⟩,
  ⟨22445634372391, 3, [0, 1, 3, 7], 16⟩, ⟨23536556065575, 3, [0, 3, 5, 8], 17⟩, ⟨24361189786407, 3, [0, 1, 7, 8], 21⟩, ⟨26835090957095, 3, [0, 1, 3, 4], 17⟩, ⟨26577392911143, 2, [0, 1, 7, 8, 9], 15⟩, ⟨27934602576679, 3, [0, 3, 8], 15⟩,
  ⟨29034114204455, 3, [0, 1, 3, 8], 22⟩, ⟨18039014703911, 3, [0, 1, 3, 6], 30⟩, ⟨19142804521783, 3, [2, 3, 5, 9], 31⟩, ⟨20238021182231, 3, [2, 3, 6], 21⟩, ⟨22462814241575, 3, [0, 1, 3, 7], 19⟩, ⟨26564508008999, 3, [0, 1, 5, 8], 22⟩
]

private theorem localIndexSound555 : checkSeedIndex localPlan555 localIndex555 = true :=
  index_of_summary_map localPlan555 (by decide +kernel)

private def localTags555 : Array Nat :=
  #[
  3065036388862362857052744223633632370145961114645823491, 396724851833192880797006345665130146891592473385839493153, 4028911426447273407636845776539378427139474620215394346, 4118643150060188369397600745206214038023307689473277995,
  3927078284404074089634601276491069816306491607865622575, 4022860717232131920790089021118744326127518632758673450, 3927078284404074068174837805564654515923107395415244843, 400274804234319549663291752406373512721928799501635223594,
  3927078284404074068174510350564029153622048645052633127, 3831295851488208095086230540936735803486412395969708074, 3160818821779622329140859866981178304317382492329541673, 398646495660258074165429645023677539544954657154290614306,
  399316911307810814157647055745677219200694229937114189855, 4022860717232131899340382847367440086447945530942099522, 2394559450322012438486670126855969150523818179583152183, 4501774342829449409473914780316249477146173626132660250,
  4501768496800599000376152050393490576919538349510688811, 3831295851486814638591189007386488433161349217418678360, 394527848127164830834521075388728702155946508674692415529, 4501768496800599000376152045404177440928872420400042005,
  1825848241324517319078856764574806035237120977822416943, 394527843742548414094660704167932291201714725911566811160, 393468287116639056854953714697909452500573922436184346644, 2394559359065967588450116204247473898346497390004801601,
  400651871656661719295106621298671173442590236710593822746, 394527842281024475678547215311816806963897487329600344145, 395389929483139247274735563251993795310815572801085243423, 2298771080231360411963577410295369535068621371134840889,
  4501768496800599000376152045404177440928872420400037913, 395198322233199728848291719722160551523144004859970785323, 395773018290753967357387290589564471641369492309690880027, 394144715471645079502913865735562768407706260686441676841,
  393564056395753059353580285939407727570333179450676543514, 2969248110027757063383897408405769486822209704735805444, 395773076751756091891842304908902280460141509730243772448, 3256601345841422223834788779657529079599167970168406057,
  395198322234448555266687670486925935503064286461998661671, 1724076483106915376025209132892765876336708304014348293, 75669699099812839428096
]

private theorem localCoverage555 :
    indexedCliqueCoverage localPlan555 localIndex555 18038997926663 35113758647103 localTags555 = true := by decide +kernel

theorem localCovered555 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18038997926663 x) (upper : packedSubset x 35113758647103)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan555 localIndex555 localIndexSound555
    localCoverage555 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows555 kept (equal rfl ▸ correct) noClique

private def localKeys556 : List Nat := [18038997926823, 18043292894119]

private def localRows556 : List LiftReceipt := [liftRows176[21]'(by decide), liftRows176[22]'(by decide)]

private theorem alignedRows556 :
    localRows556.map (fun row => row.record.core) = localKeys556 := by rfl

private def localPlan556 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[9]'(by decide), batch1[2]'(by decide), batch1[49]'(by decide), batch22[34]'(by decide), batch22[35]'(by decide), batch25[6]'(by decide),
  batch26[8]'(by decide), batch36[12]'(by decide), batch64[40]'(by decide), batch65[18]'(by decide), batch65[28]'(by decide), batch65[29]'(by decide),
  batch66[40]'(by decide), batch66[51]'(by decide), batch67[13]'(by decide), batch70[27]'(by decide), batch70[54]'(by decide), batch71[38]'(by decide),
  batch73[42]'(by decide), batch79[16]'(by decide), batch83[12]'(by decide), batch86[57]'(by decide), batch94[50]'(by decide), batch94[62]'(by decide),
  batch96[7]'(by decide)
]
  ears := #[]
  accepted := localKeys556.contains
  exactCore := true

private def localIndex556 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901559235215, 3, [1, 3, 5, 9], 44⟩, ⟨18038997926671, 3, [2, 3, 8], 26⟩, ⟨17901558981519, 2, [0, 3, 4, 5, 6], 28⟩, ⟨18038997926687, 3, [1, 2, 8], 33⟩, ⟨18038997926703, 2, [1, 2, 3, 8, 9], 29⟩, ⟨18039065559591, 3, [3, 4, 5, 6], 30⟩,
  ⟨18041145410343, 2, [0, 3, 4, 5, 9], 22⟩, ⟨20242316149287, 3, [1, 6, 7], 18⟩, ⟨18038997934759, 3, [0, 3, 4], 39⟩, ⟨18038998188711, 2, [0, 1, 3, 5, 9], 28⟩, ⟨18038998450959, 2, [1, 2, 3, 8, 9], 27⟩, ⟨18038998450855, 3, [0, 1, 3, 9], 23⟩,
  ⟨18039014703911, 3, [0, 2, 3, 6], 26⟩, ⟨18039031480999, 3, [0, 1, 3, 9], 23⟩, ⟨18039065035431, 3, [0, 5, 6], 24⟩, ⟨18043326448423, 3, [0, 5, 8, 9], 25⟩, ⟨18047587861159, 3, [0, 3, 7], 21⟩, ⟨18056177795751, 3, [0, 7, 8, 9], 23⟩,
  ⟨18588753740455, 3, [2, 3, 8], 21⟩, ⟨20238021182119, 3, [3, 4, 8], 17⟩, ⟨22437044437671, 3, [0, 1, 3, 9], 31⟩, ⟨26835090948775, 2, [0, 1, 3, 8, 9], 15⟩, ⟨18039014703911, 3, [0, 1, 3, 6], 30⟩, ⟨18039065035431, 3, [0, 1, 3, 9], 30⟩,
  ⟨18047587861159, 3, [0, 1, 3, 9], 39⟩
]

private theorem localIndexSound556 : checkSeedIndex localPlan556 localIndex556 = true :=
  index_of_summary_map localPlan556 (by decide +kernel)

private def localTags556 : Array Nat :=
  #[
  2490341791983227017628437837943083635804101224977727496, 394240494891038949796689813909340921704488451726559412255, 4118643150060188369397556847851287167741872675028865043, 2969248201127688892167730389767746087664980960413548591,
  2496298963600817771914390914044210950686124434795139085, 7470981529407788341269462441153543395230223038056235039, 5990786645869183444887038595928840382519018757881860
]

private theorem localCoverage556 :
    indexedCliqueCoverage localPlan556 localIndex556 18038997926535 35113758647231 localTags556 = true := by decide +kernel

theorem localCovered556 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18038997926535 x) (upper : packedSubset x 35113758647231)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan556 localIndex556 localIndexSound556
    localCoverage556 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows556 kept (equal rfl ▸ correct) noClique

private def localKeys557 : List Nat := [18038997926479, 18038997926503, 18038997926519, 18038997926743, 18038997926759, 18038997926775, 18038997934671, 18038998450767, 18039065035343, 18041145410151, 18041145410167, 18043292893775, 18043292893799, 18043292893815, 18045440377447, 18045440377463, 18047587861071, 18588753740367, 19138509554255, 19138509554279, 19138509554295, 19138509554519, 19138509554535, 19138509554551, 19140657037927, 19140657037943, 19142804521575, 19142804521591, 19144952005223, 19144952005239, 19688265368143, 20238021182031, 20238021190223, 26835090948687, 26835091472975, 26835158057551]

private def localRows557 : List LiftReceipt := [liftRows177[7]'(by decide), liftRows176[23]'(by decide), liftRows176[31]'(by decide), liftRows177[23]'(by decide), liftRows177[21]'(by decide), liftRows177[25]'(by decide), liftRows177[19]'(by decide), liftRows177[17]'(by decide), liftRows177[15]'(by decide), liftRows176[27]'(by decide), liftRows177[3]'(by decide), liftRows177[14]'(by decide), liftRows176[25]'(by decide), liftRows177[1]'(by decide), liftRows176[29]'(by decide), liftRows177[5]'(by decide), liftRows177[13]'(by decide), liftRows177[11]'(by decide), liftRows177[10]'(by decide), liftRows176[24]'(by decide), liftRows177[0]'(by decide), liftRows177[24]'(by decide), liftRows177[22]'(by decide), liftRows177[26]'(by decide), liftRows176[28]'(by decide), liftRows177[4]'(by decide), liftRows176[26]'(by decide), liftRows177[2]'(by decide), liftRows176[30]'(by decide), liftRows177[6]'(by decide), liftRows177[12]'(by decide), liftRows177[9]'(by decide), liftRows177[20]'(by decide), liftRows177[8]'(by decide), liftRows177[18]'(by decide), liftRows177[16]'(by decide)]

private theorem alignedRows557 :
    localRows557.map (fun row => row.record.core) = localKeys557 := by rfl

private def localPlan557 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch1[31]'(by decide), batch2[59]'(by decide), batch6[49]'(by decide), batch8[5]'(by decide), batch8[61]'(by decide), batch15[20]'(by decide),
  batch17[45]'(by decide), batch20[3]'(by decide), batch21[24]'(by decide), batch22[32]'(by decide), batch22[33]'(by decide), batch22[36]'(by decide),
  batch22[52]'(by decide), batch23[28]'(by decide), batch23[29]'(by decide), batch23[39]'(by decide), batch24[18]'(by decide), batch24[19]'(by decide),
  batch24[20]'(by decide), batch24[40]'(by decide), batch24[41]'(by decide), batch24[52]'(by decide), batch24[57]'(by decide), batch24[63]'(by decide),
  batch25[10]'(by decide), batch26[6]'(by decide), batch26[7]'(by decide), batch26[8]'(by decide), batch26[33]'(by decide), batch26[43]'(by decide),
  batch26[44]'(by decide), batch26[47]'(by decide), batch26[58]'(by decide), batch26[63]'(by decide), batch27[2]'(by decide), batch27[3]'(by decide),
  batch27[29]'(by decide), batch30[8]'(by decide), batch33[9]'(by decide), batch35[15]'(by decide), batch35[57]'(by decide), batch35[58]'(by decide),
  batch36[2]'(by decide), batch36[10]'(by decide), batch36[11]'(by decide), batch36[12]'(by decide), batch37[22]'(by decide), batch37[57]'(by decide),
  batch38[5]'(by decide), batch38[6]'(by decide), batch38[36]'(by decide), batch38[55]'(by decide), batch40[9]'(by decide), batch40[13]'(by decide),
  batch40[26]'(by decide), batch40[28]'(by decide), batch64[39]'(by decide), batch65[27]'(by decide), batch65[32]'(by decide), batch66[50]'(by decide),
  batch67[17]'(by decide), batch69[63]'(by decide), batch70[0]'(by decide), batch70[32]'(by decide), batch73[46]'(by decide), batch73[61]'(by decide),
  batch74[15]'(by decide), batch74[46]'(by decide), batch74[55]'(by decide), batch76[57]'(by decide), batch77[1]'(by decide), batch77[19]'(by decide),
  batch77[52]'(by decide), batch79[35]'(by decide), batch79[53]'(by decide), batch80[11]'(by decide), batch80[44]'(by decide), batch82[36]'(by decide),
  batch83[10]'(by decide), batch83[11]'(by decide), batch87[38]'(by decide), batch88[3]'(by decide), batch88[25]'(by decide), batch97[1]'(by decide),
  batch97[2]'(by decide), batch97[23]'(by decide), batch98[7]'(by decide)
]
  ears := #[]
  accepted := localKeys557.contains
  exactCore := true

private def localIndex557 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨26699799478807, 3, [0, 4, 8], 17⟩, ⟨17901559235159, 3, [0, 3, 5, 9], 44⟩, ⟨17901575750231, 3, [3, 5, 8], 26⟩, ⟨17901592535567, 2, [0, 1, 3, 4, 6], 24⟩, ⟨17901626081879, 2, [0, 1, 3, 5, 6], 23⟩, ⟨17903706456887, 3, [0, 3, 4, 9], 29⟩,
  ⟨17905853948431, 3, [0, 1, 4, 7], 22⟩, ⟨17910149431823, 3, [5, 6, 7, 9], 25⟩, ⟨17918738842199, 3, [0, 2, 3, 9], 25⟩, ⟨18038997926495, 3, [0, 2, 8], 33⟩, ⟨18038997926511, 3, [2, 3, 8], 33⟩, ⟨18038997926735, 3, [1, 2, 8, 9], 35⟩,
  ⟨18038997934695, 2, [2, 3, 4, 8], 28⟩, ⟨18038998188623, 2, [0, 1, 2, 3, 5], 27⟩, ⟨17764120281703, 3, [0, 3, 5, 9], 44⟩, ⟨18038998450791, 3, [0, 3, 8, 9], 35⟩, ⟨18039014703695, 3, [1, 2, 8, 9], 40⟩, ⟨17764136796775, 3, [3, 5, 8], 26⟩,
  ⟨18039014703895, 2, [0, 2, 3, 6, 9], 25⟩, ⟨18039031480911, 3, [1, 2, 8, 9], 22⟩, ⟨18039031480935, 3, [0, 3, 8, 9], 35⟩, ⟨18039032005135, 3, [0, 1, 2, 3], 30⟩, ⟨17764187128423, 2, [0, 2, 3, 5, 6], 23⟩, ⟨18039065043471, 2, [0, 1, 2, 3, 4], 23⟩,
  ⟨18039098589711, 3, [1, 2, 8, 9], 30⟩, ⟨18041145410127, 3, [2, 3, 5, 9], 24⟩, ⟨18041145410327, 2, [0, 3, 4, 5, 9], 22⟩, ⟨18041145410343, 2, [0, 3, 4, 5, 9], 22⟩, ⟨18043293417999, 3, [2, 3, 5], 24⟩, ⟨18047587861095, 3, [0, 3, 9], 23⟩,
  ⟨18047587861271, 3, [0, 3, 7], 21⟩, ⟨18047587869199, 2, [0, 1, 2, 3, 4], 20⟩, ⟨18047654969871, 2, [1, 2, 6, 8, 9], 20⟩, ⟨18051882828303, 3, [2, 7, 9], 21⟩, ⟨18056177795663, 2, [1, 2, 7, 8, 9], 19⟩, ⟨17781299888743, 3, [0, 1, 3, 9], 25⟩,
  ⟨18451314786903, 3, [2, 3, 8], 28⟩, ⟨18313875833447, 3, [1, 3, 8], 28⟩, ⟨19142804521487, 3, [2, 3, 5], 15⟩, ⟨20104877195831, 3, [3, 6, 7], 24⟩, ⟨20238021182055, 3, [3, 4, 8], 17⟩, ⟨20238021182231, 3, [3, 4, 8], 17⟩,
  ⟨20100582752783, 3, [1, 5, 7], 17⟩, ⟨20240168665639, 3, [0, 4, 9], 19⟩, ⟨20242316149263, 3, [2, 3, 7], 21⟩, ⟨20242316149287, 3, [1, 6, 7], 18⟩, ⟨22299672592911, 2, [1, 2, 6, 7, 8], 15⟩, ⟨22306047934999, 3, [5, 7, 9], 23⟩,
  ⟨22437044437583, 3, [1, 2, 7, 8], 17⟩, ⟨22437044437607, 3, [0, 3, 9], 15⟩, ⟨23403412079127, 3, [3, 5, 7, 8], 31⟩, ⟨26697651995223, 2, [0, 2, 3, 8, 9], 14⟩, ⟨26560213041767, 2, [0, 1, 3, 8, 9], 14⟩, ⟨26835090956815, 2, [0, 1, 2, 3, 4], 14⟩,
  ⟨26701946962447, 3, [1, 5, 8], 15⟩, ⟨26706241929743, 2, [1, 2, 6, 8, 9], 14⟩, ⟨18038997934871, 3, [0, 3, 4], 39⟩, ⟨18038998450775, 3, [0, 3, 8, 9], 35⟩, ⟨17901559505487, 2, [3, 4, 5, 6, 7], 27⟩, ⟨18039031480919, 3, [0, 3, 8, 9], 35⟩,
  ⟨18039065559631, 3, [1, 2, 8, 9], 30⟩, ⟨18043292894039, 3, [0, 2, 5, 9], 27⟩, ⟨18043292894055, 3, [1, 3, 5, 9], 31⟩, ⟨18043360002575, 3, [2, 3, 6], 26⟩, ⟨18588753748551, 3, [0, 2, 3, 8], 24⟩, ⟨18451315311183, 2, [1, 2, 3, 4, 5], 19⟩,
  ⟨18451381895759, 2, [2, 3, 4, 5, 6], 19⟩, ⟨18593048707663, 3, [0, 2, 3, 5], 33⟩, ⟨18459904721487, 2, [1, 2, 3, 4, 7], 19⟩, ⟨19138509562383, 3, [0, 2, 4, 8], 24⟩, ⟨19138510078543, 3, [1, 2, 8], 24⟩, ⟨19138576663119, 2, [1, 2, 3, 6, 8], 18⟩,
  ⟨19147099488783, 3, [2, 3, 6], 21⟩, ⟨20238088290895, 2, [1, 2, 3, 6, 8], 17⟩, ⟨20109172163151, 3, [3, 4, 6, 7], 21⟩, ⟨20787776995919, 3, [2, 3, 8], 17⟩, ⟨21337532809807, 3, [2, 3, 8], 15⟩, ⟨22303900451383, 3, [0, 3, 5, 7], 39⟩,
  ⟨22437044437607, 3, [0, 3, 7], 19⟩, ⟨22437044437783, 3, [0, 2, 3, 9], 31⟩, ⟨27247407809103, 2, [1, 2, 3, 4, 5], 15⟩, ⟨27934602576463, 3, [2, 3, 8], 15⟩, ⟨29034114204239, 3, [1, 2, 3, 8], 22⟩, ⟨20238021182055, 3, [2, 3, 8], 21⟩,
  ⟨20238021182231, 3, [2, 3, 6], 21⟩, ⟨20787776995919, 3, [0, 2, 3, 8], 24⟩, ⟨26701946962447, 3, [1, 2, 5, 8], 22⟩
]

private theorem localIndexSound557 : checkSeedIndex localPlan557 localIndex557 = true :=
  index_of_summary_map localPlan557 (by decide +kernel)

private def localTags557 : Array Nat :=
  #[
  2490341791983227017628437837943083635804101224975302663, 397018188365409130610454782210280671304571025719426023455, 3166800839415670568529839890051020447950432195989540904, 4022860808577391321470143700864017634474625944546377762,
  3735507572652208844953493675656777714954440925032415275, 4501768496800599021644127591388348970577832417784561704, 4022860717232131899340382852315649097785265546018558004, 396443540628082350312355020934184772374230378871534845995,
  1245218394640116215344106256819310096661577392541863973, 3927078284404074068174510350563953649944489787382759442, 399795835071726916835326367998257610419182943250384879658, 4501768496800599000376152045404177442080966993747644499,
  393091145249080935687923869787022356419125263649758580787, 399795760535143412959277539605379305453162968269891571741, 3166800838813550107902723034803832931479949775462797355, 4022860808555080027248239091986303514905561389106397218,
  393761562356730363000881558385968733713595801866924392491, 3065036388862362857052744223633632370134420636574683137, 4118643241560148300986811132074129967982576777790881825, 399598275126288966495919504330703616580394488231888027695,
  4022860809357907195093092194702839046377949541696540754, 4118643150060188369397556852804257523537075480290066475, 3927078284404074068174835032570503925247895288516378671, 396922457176303827433901261230781241499994329559213998122,
  3927078284404074068174510350564029190516662567824461868, 394719461221639039873479030783749562571340623560200355882, 3160818821779622307883271851110266931520450417850777626, 398550710304538235530267140904084532190483367757261242402,
  2394559359065967588045114117840953923889773071623983138, 397395318632321705471095133865976766427400416075953668122, 394719377916023411266803777798368944324786961400212361264, 1245219856140357006088417255670114357740545209499062295,
  3927078284404074068174510350563953649944489787382759442, 399795836533228554166229286201942443135466244381294133290, 393474236980726157508405774056544971612507646215529500755, 3735507572652208823695905100241729135252973076922302469,
  4501768496800599021649319967473837386651085878483025960, 397784363152373050316799340943267942979582728987447595059, 3256601254607680139049144342970379946981235082940387329, 4118643150061596819584715987642345388963224091902869543,
  394048931577315377535348308233790974855015659631124086831, 5625253940323380615417503485967
]

private theorem localCoverage557 :
    indexedCliqueCoverage localPlan557 localIndex557 18038997926471 35113758647295 localTags557 = true := by decide +kernel

theorem localCovered557 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18038997926471 x) (upper : packedSubset x 35113758647295)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan557 localIndex557 localIndexSound557
    localCoverage557 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows557 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8

namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys558 : List Nat := []

private def localRows558 : List LiftReceipt := []

private theorem alignedRows558 :
    localRows558.map (fun row => row.record.core) = localKeys558 := by rfl

private def localPlan558 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  
]
  ears := #[]
  accepted := localKeys558.contains
  exactCore := true

private def localIndex558 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound558 : checkSeedIndex localPlan558 localIndex558 = true :=
  index_of_summary_map localPlan558 (by decide +kernel)

private def localTags558 : Array Nat :=
  #[
  46
]

private theorem localCoverage558 :
    indexedCliqueCoverage localPlan558 localIndex558 18038997930503 35113758650887 localTags558 = true := by decide +kernel

theorem localCovered558 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18038997930503 x) (upper : packedSubset x 35113758650887)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan558 localIndex558 localIndexSound558
    localCoverage558 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows558 kept (equal rfl ▸ correct) noClique

private def localKeys559 : List Nat := [18038997930535, 18039031484967, 18039065039399, 18041145414183, 18041178968615, 18043292897831, 18047587865127, 18047621419559, 18049735348775, 18049768903207, 18056177799719, 18588753744423, 19138509558311, 19138543112743, 19140657041959, 19140690596391, 19147099492903, 19147133047335, 19149246976551, 19149280530983, 20238021186087, 20787776999975, 21337532813863, 22437044441639, 22437077996071, 22439191925287, 22439225479719, 22445634376231, 22445667930663, 22447781859879, 22447815414311, 23536556069415, 23536589623847, 23538703553063, 23538737107495, 23545146004007, 23545179558439, 23547293487655, 23547327042087, 24636067697191, 24644657631783, 26835090952743, 26835158061607, 29034114208295]

private def localRows559 : List LiftReceipt := [liftRows177[27]'(by decide), liftRows178[23]'(by decide), liftRows178[21]'(by decide), liftRows178[13]'(by decide), liftRows178[31]'(by decide), liftRows178[12]'(by decide), liftRows178[7]'(by decide), liftRows178[27]'(by decide), liftRows178[17]'(by decide), liftRows179[3]'(by decide), liftRows178[6]'(by decide), liftRows178[4]'(by decide), liftRows178[1]'(by decide), liftRows178[25]'(by decide), liftRows178[15]'(by decide), liftRows179[1]'(by decide), liftRows178[10]'(by decide), liftRows178[29]'(by decide), liftRows178[19]'(by decide), liftRows179[5]'(by decide), liftRows177[30]'(by decide), liftRows178[5]'(by decide), liftRows178[3]'(by decide), liftRows177[29]'(by decide), liftRows178[24]'(by decide), liftRows178[14]'(by decide), liftRows179[0]'(by decide), liftRows178[8]'(by decide), liftRows178[28]'(by decide), liftRows178[18]'(by decide), liftRows179[4]'(by decide), liftRows178[2]'(by decide), liftRows178[26]'(by decide), liftRows178[16]'(by decide), liftRows179[2]'(by decide), liftRows178[11]'(by decide), liftRows178[30]'(by decide), liftRows178[20]'(by decide), liftRows179[6]'(by decide), liftRows178[0]'(by decide), liftRows178[9]'(by decide), liftRows177[28]'(by decide), liftRows178[22]'(by decide), liftRows177[31]'(by decide)]

private theorem alignedRows559 :
    localRows559.map (fun row => row.record.core) = localKeys559 := by rfl

private def localPlan559 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch23[45]'(by decide), batch24[26]'(by decide), batch25[6]'(by decide), batch26[19]'(by decide), batch26[22]'(by decide), batch26[40]'(by decide),
  batch26[53]'(by decide), batch27[0]'(by decide), batch27[20]'(by decide), batch27[21]'(by decide), batch36[5]'(by decide), batch36[10]'(by decide),
  batch36[12]'(by decide), batch38[16]'(by decide), batch40[25]'(by decide), batch40[27]'(by decide), batch40[29]'(by decide), batch41[1]'(by decide),
  batch67[1]'(by decide), batch67[27]'(by decide), batch70[14]'(by decide), batch70[28]'(by decide), batch70[48]'(by decide), batch71[13]'(by decide),
  batch71[50]'(by decide), batch72[4]'(by decide), batch72[13]'(by decide), batch72[22]'(by decide), batch74[10]'(by decide), batch74[18]'(by decide),
  batch74[40]'(by decide), batch74[48]'(by decide), batch74[58]'(by decide), batch75[4]'(by decide), batch77[22]'(by decide), batch77[43]'(by decide),
  batch77[56]'(by decide), batch78[12]'(by decide), batch79[37]'(by decide), batch79[57]'(by decide), batch80[1]'(by decide), batch80[50]'(by decide),
  batch83[53]'(by decide), batch83[58]'(by decide), batch84[22]'(by decide), batch85[16]'(by decide), batch87[10]'(by decide), batch87[24]'(by decide),
  batch87[39]'(by decide), batch88[5]'(by decide), batch98[16]'(by decide), batch99[11]'(by decide)
]
  ears := #[]
  accepted := localKeys559.contains
  exactCore := true

private def localIndex559 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17764120547879, 3, [0, 3, 4, 5], 19⟩, ⟨18039014707751, 3, [0, 6, 8], 26⟩, ⟨18039065559591, 3, [3, 4, 5, 6], 30⟩, ⟨18041145934375, 3, [0, 4, 5, 9], 23⟩, ⟨18041212518951, 3, [0, 6, 7], 26⟩, ⟨18043360002599, 3, [0, 3, 6], 24⟩,
  ⟨17772710478375, 3, [5, 6, 7, 9], 25⟩, ⟨18051882828327, 3, [0, 6, 7, 9], 21⟩, ⟨17781333443111, 3, [5, 7, 8, 9], 25⟩, ⟨18056244904487, 2, [0, 6, 7, 8, 9], 19⟩, ⟨19963176829479, 3, [0, 1, 8, 9], 18⟩, ⟨20240168665639, 3, [0, 4, 9], 19⟩,
  ⟨20242316149287, 3, [1, 6, 7], 18⟩, ⟨22162233639463, 2, [0, 1, 6, 7, 8], 15⟩, ⟨26562360525351, 3, [0, 4, 8], 17⟩, ⟨26564508008999, 3, [0, 5, 8], 15⟩, ⟨26568802976295, 2, [0, 1, 6, 8, 9], 14⟩, ⟨31233137459751, 3, [0, 1, 7, 8], 17⟩,
  ⟨17764154102311, 3, [3, 5, 7, 8], 35⟩, ⟨17764220686887, 3, [0, 3, 4, 6], 25⟩, ⟨17768415515175, 3, [0, 3, 5, 9], 41⟩, ⟨17768448545319, 3, [0, 3, 9], 23⟩, ⟨17770562474535, 2, [0, 3, 4, 7, 9], 22⟩, ⟨18047654973991, 3, [0, 3, 4, 6], 22⟩,
  ⟨18056178324007, 3, [0, 3, 5, 7], 23⟩, ⟨17783447376423, 3, [0, 4, 7, 9], 31⟩, ⟨17785594860071, 3, [0, 3, 7, 9], 33⟩, ⟨18064767734311, 3, [0, 3, 6, 7], 19⟩, ⟨18313909391911, 3, [6, 7, 8], 20⟩, ⟨18313942946343, 3, [6, 7, 8], 19⟩,
  ⟨18316023321127, 2, [0, 1, 4, 6, 9], 19⟩, ⟨18318170804775, 3, [0, 3, 6, 7], 37⟩, ⟨18322465772071, 3, [4, 6, 7], 21⟩, ⟨18331055706663, 3, [0, 7, 8], 28⟩, ⟨18863698760231, 3, [0, 3, 6, 8], 33⟩, ⟨18867926618663, 3, [0, 3, 9], 23⟩,
  ⟨19155689423399, 3, [0, 3, 7, 8], 19⟩, ⟨19413387465255, 3, [1, 3, 4, 8], 28⟩, ⟨19963210388007, 3, [0, 3, 4, 6], 22⟩, ⟨19971733213735, 3, [0, 3, 4, 6], 15⟩, ⟨19980323148327, 3, [0, 3, 4, 7], 21⟩, ⟨21071244837415, 3, [0, 3, 6], 18⟩,
  ⟨22441339404839, 3, [0, 5, 8, 9], 31⟩, ⟨22454224310823, 3, [0, 3, 7, 8], 19⟩, ⟨22711922348583, 3, [1, 7, 8], 28⟩, ⟨25735579320871, 3, [1, 7, 8], 21⟩, ⟨26560246600231, 3, [0, 3, 6, 8], 20⟩, ⟨26577392914983, 2, [0, 1, 7, 8, 9], 15⟩,
  ⟨27109968859687, 3, [0, 6, 8], 15⟩, ⟨27659724673575, 3, [0, 3, 8], 26⟩, ⟨29308992111143, 3, [0, 4, 8], 23⟩, ⟨21346122744359, 3, [1, 6, 7], 21⟩
]

private theorem localIndexSound559 : checkSeedIndex localPlan559 localIndex559 = true :=
  index_of_summary_map localPlan559 (by decide +kernel)

private def localTags559 : Array Nat :=
  #[
  4022860717232131899340382847367440085295850725666455571, 4501768496912104768078583819933937514683948817183604779, 4501768496801984630210600506719688455480652270177685521, 4501768496801993839107347913429027013448354561442779185,
  396156146561501185843818040621917190126665078292649611314, 4501768587564634000105566885353886226400433868149690404, 4501768496800599021519185487194251236220254426153750544, 3735507572653602641517693044239000969517469170194386960,
  392995349662582033259221366811615795139837580579820863528, 4501768587520032509708505639070814789855137144869290016, 395198290079671686126899502948535282900433418804634783758, 393659860751462485647546451383806580215384990415715438617,
  394719412991616686158064354089401063829225826497677824011, 4501774342829449409473914780316249477146173626132664342, 3160818821779622329042204562866722377523859101288108045, 393282679331991219957892591797998042794956768126085562402,
  3262551119029290269082583267201601836482856439450828841, 3933020840892401136778170780276533206565038926034632743, 3071008175496330684814578806447831190620786928116236330, 393659860751462485647546451383806580215384990415715434529,
  393091133556443414792723781593838098790303099821539004426, 393378458841793700680470916784036989918536943782754451490, 394336256953787918753372177966022664685063194899571671081, 392899565767581923284597474298479694784030312071413436435,
  75577468475643265224724
]

private theorem localCoverage559 :
    indexedCliqueCoverage localPlan559 localIndex559 18038997930535 35113758380583 localTags559 = true := by decide +kernel

theorem localCovered559 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18038997930535 x) (upper : packedSubset x 35113758380583)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan559 localIndex559 localIndexSound559
    localCoverage559 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows559 kept (equal rfl ▸ correct) noClique

private def localKeys560 : List Nat := [18038998192679, 18039031747111, 18041145676327, 18041179230759, 18047588127271, 18047621681703, 18049735610919, 18049769165351, 19138509820455, 19138543374887, 19140657304103, 19140690858535, 19147099755047, 19147133309479, 19149247238695, 19149280793127, 22437044703783, 22437078258215, 22439192187431, 22439225741863, 22445634638375, 22445668192807, 22447782122023, 22447815676455, 23536556331559, 23536589885991, 23538703815207, 23538737369639, 23545146266151, 23545179820583, 23547293749799, 23547327304231, 26835091214887]

private def localRows560 : List LiftReceipt := [liftRows179[7]'(by decide), liftRows179[24]'(by decide), liftRows179[16]'(by decide), liftRows180[0]'(by decide), liftRows179[12]'(by decide), liftRows179[28]'(by decide), liftRows179[20]'(by decide), liftRows180[4]'(by decide), liftRows179[10]'(by decide), liftRows179[26]'(by decide), liftRows179[18]'(by decide), liftRows180[2]'(by decide), liftRows179[14]'(by decide), liftRows179[30]'(by decide), liftRows179[22]'(by decide), liftRows180[6]'(by decide), liftRows179[9]'(by decide), liftRows179[25]'(by decide), liftRows179[17]'(by decide), liftRows180[1]'(by decide), liftRows179[13]'(by decide), liftRows179[29]'(by decide), liftRows179[21]'(by decide), liftRows180[5]'(by decide), liftRows179[11]'(by decide), liftRows179[27]'(by decide), liftRows179[19]'(by decide), liftRows180[3]'(by decide), liftRows179[15]'(by decide), liftRows179[31]'(by decide), liftRows179[23]'(by decide), liftRows180[7]'(by decide), liftRows179[8]'(by decide)]

private theorem alignedRows560 :
    localRows560.map (fun row => row.record.core) = localKeys560 := by rfl

private def localPlan560 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch23[45]'(by decide), batch24[26]'(by decide), batch25[5]'(by decide), batch26[32]'(by decide), batch26[53]'(by decide), batch27[20]'(by decide),
  batch36[1]'(by decide), batch40[25]'(by decide), batch40[29]'(by decide), batch41[1]'(by decide), batch67[1]'(by decide), batch71[48]'(by decide),
  batch71[50]'(by decide), batch72[4]'(by decide), batch72[25]'(by decide), batch73[58]'(by decide), batch74[40]'(by decide), batch87[10]'(by decide),
  batch88[5]'(by decide), batch94[48]'(by decide), batch95[50]'(by decide)
]
  ears := #[]
  accepted := localKeys560.contains
  exactCore := true

private def localIndex560 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17764120547879, 3, [0, 3, 4, 5], 19⟩, ⟨18039014707751, 3, [0, 6, 8], 26⟩, ⟨17764187390503, 2, [0, 2, 4, 5, 6], 23⟩, ⟨18043293155879, 3, [0, 7, 8, 9], 35⟩, ⟨17772710478375, 3, [5, 6, 7, 9], 25⟩, ⟨17781333443111, 3, [5, 7, 8, 9], 25⟩,
  ⟨20238021444135, 3, [1, 4, 8], 21⟩, ⟨26562360525351, 3, [0, 4, 8], 17⟩, ⟨26568802976295, 2, [0, 1, 6, 8, 9], 14⟩, ⟨31233137459751, 3, [0, 1, 7, 8], 17⟩, ⟨17764154102311, 3, [3, 5, 7, 8], 35⟩, ⟨18056178061863, 3, [0, 4, 5, 7], 19⟩,
  ⟨18056178324007, 3, [0, 3, 5, 7], 23⟩, ⟨17783447376423, 3, [0, 4, 7, 9], 31⟩, ⟨17789890085415, 3, [0, 2, 5, 7], 25⟩, ⟨18588754006535, 3, [1, 4, 8], 21⟩, ⟨18316023321127, 2, [0, 1, 4, 6, 9], 19⟩, ⟨26560246600231, 3, [0, 3, 6, 8], 20⟩,
  ⟨27659724673575, 3, [0, 3, 8], 26⟩, ⟨18039014707751, 3, [0, 4, 6, 8], 41⟩, ⟨17766268293639, 2, [0, 2, 3, 5, 7], 24⟩
]

private theorem localIndexSound560 : checkSeedIndex localPlan560 localIndex560 = true :=
  index_of_summary_map localPlan560 (by decide +kernel)

private def localTags560 : Array Nat :=
  #[
  4022860717232131899340382847367440085295850725666455571, 394042984636677573593436571573797090652337299218475450411, 3927078284404074089349019794440973108921596654268645419, 4501768496800599021467583947268983973820663356103262250,
  3735507572652208844818492293516862309587296977502801928, 4022860807819141803378441398565158071816215953890934824, 3831295851488201629451254218875665903721951875663069227, 4118643150061570617478677459812151481841071700063158313,
  2969248200860078928881146725339276804282439736331075631, 4501768587586934745304097508495421944673082229387231264, 393761568202668630903269553699266799156986710463074406409, 393085174923637775283967869722994433491280318654287319045,
  392803771642898258673321058766968046752179318719236345862, 4124578308343194658202243958802682121580898752640585731, 392899555446774747743152428432312955497824716398416429103, 4501768587386228038517321900221600480219246976100012047,
  393857349173772042250130174067136409388130008062761504776, 3735507572652208823695905100241729136400845555682709509, 1400283259775244907151772403094864127791104
]

private theorem localCoverage560 :
    indexedCliqueCoverage localPlan560 localIndex560 18038998192679 35113758642727 localTags560 = true := by decide +kernel

theorem localCovered560 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18038998192679 x) (upper : packedSubset x 35113758642727)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan560 localIndex560 localIndexSound560
    localCoverage560 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows560 kept (equal rfl ▸ correct) noClique

private def localKeys561 : List Nat := []

private def localRows561 : List LiftReceipt := []

private theorem alignedRows561 :
    localRows561.map (fun row => row.record.core) = localKeys561 := by rfl

private def localPlan561 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch22[58]'(by decide), batch23[35]'(by decide), batch24[26]'(by decide), batch24[46]'(by decide), batch25[5]'(by decide), batch26[22]'(by decide),
  batch26[28]'(by decide), batch26[32]'(by decide), batch26[40]'(by decide), batch27[21]'(by decide), batch65[34]'(by decide), batch66[41]'(by decide),
  batch69[38]'(by decide), batch70[59]'(by decide), batch71[41]'(by decide), batch73[49]'(by decide), batch76[56]'(by decide), batch79[37]'(by decide),
  batch96[45]'(by decide)
]
  ears := #[]
  accepted := localKeys561.contains
  exactCore := true

private def localIndex561 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨18038997938727, 3, [0, 1, 3, 4], 17⟩, ⟨18038998196775, 3, [0, 1, 4, 5], 22⟩, ⟨18039014707751, 3, [0, 6, 8], 26⟩, ⟨17764153582119, 2, [0, 2, 3, 4, 6], 24⟩, ⟨17764187390503, 2, [0, 2, 4, 5, 6], 23⟩, ⟨18041212518951, 3, [0, 6, 7], 26⟩,
  ⟨17768414994983, 3, [0, 2, 4, 7], 22⟩, ⟨18043293155879, 3, [0, 7, 8, 9], 35⟩, ⟨18043360002599, 3, [0, 3, 6], 24⟩, ⟨18056244904487, 2, [0, 6, 7, 8, 9], 19⟩, ⟨17764120556071, 2, [3, 4, 5, 6, 7], 27⟩, ⟨18039014973991, 2, [0, 2, 4, 5, 6], 26⟩,
  ⟨18041145422375, 3, [0, 6, 7], 25⟩, ⟨18047587873319, 3, [0, 3, 4, 6], 22⟩, ⟨18056177807911, 3, [0, 3, 4, 7], 22⟩, ⟨18313875845671, 3, [0, 1, 4], 19⟩, ⟨19138509562407, 3, [1, 3, 4, 8], 22⟩, ⟨19963210388007, 3, [0, 3, 4, 6], 22⟩,
  ⟨18588820857383, 3, [0, 1, 8, 9], 21⟩
]

private theorem localIndexSound561 : checkSeedIndex localPlan561 localIndex561 = true :=
  index_of_summary_map localPlan561 (by decide +kernel)

private def localTags561 : Array Nat :=
  #[
  392318916922602781608368085043970437373318686065789435922, 3831295851486814617343983049878252969701830546942791696, 393282657499830660404442883429595558153057132316555477033, 393378439932658718916163104139667549973914080035040919571,
  4106
]

private theorem localCoverage561 :
    indexedCliqueCoverage localPlan561 localIndex561 18038997938727 35113758650919 localTags561 = true := by decide +kernel

theorem localCovered561 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18038997938727 x) (upper : packedSubset x 35113758650919)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan561 localIndex561 localIndexSound561
    localCoverage561 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows561 kept (equal rfl ▸ correct) noClique

private def localKeys562 : List Nat := [18038997930519, 18038998192663, 18039031484951, 18039031747095, 18041145414167, 18041145676311, 18041178968599, 18041179230743, 18047587865111, 18047588127255, 18047621419543, 18047621681687, 18049735348759, 18049735610903, 18049768903191, 18049769165335, 19138509558295, 19138509820439, 19138543112727, 19138543374871, 19140657041943, 19140657304087, 19140690596375, 19140690858519, 19147099492887, 19147099755031, 19147133047319, 19147133309463, 19149246976535, 19149247238679, 19149280530967, 19149280793111, 22437044441623, 22437044703767, 22437077996055, 22437078258199, 22439191925271, 22439192187415, 22439225479703, 22439225741847, 22445634376215, 22445634638359, 22445667930647, 22445668192791, 22447781859863, 22447782122007, 22447815414295, 22447815676439, 23536556069399, 23536556331543, 23536589623831, 23536589885975, 23538703553047, 23538703815191, 23538737107479, 23538737369623, 23545146003991, 23545146266135, 23545179558423, 23545179820567, 23547293487639, 23547293749783, 23547327042071, 23547327304215, 26835090952727]

private def localRows562 : List LiftReceipt := [liftRows180[8]'(by decide), liftRows181[9]'(by decide), liftRows180[25]'(by decide), liftRows181[25]'(by decide), liftRows180[17]'(by decide), liftRows181[17]'(by decide), liftRows181[1]'(by decide), liftRows182[1]'(by decide), liftRows180[13]'(by decide), liftRows181[13]'(by decide), liftRows180[29]'(by decide), liftRows181[29]'(by decide), liftRows180[21]'(by decide), liftRows181[21]'(by decide), liftRows181[5]'(by decide), liftRows182[5]'(by decide), liftRows180[11]'(by decide), liftRows181[11]'(by decide), liftRows180[27]'(by decide), liftRows181[27]'(by decide), liftRows180[19]'(by decide), liftRows181[19]'(by decide), liftRows181[3]'(by decide), liftRows182[3]'(by decide), liftRows180[15]'(by decide), liftRows181[15]'(by decide), liftRows180[31]'(by decide), liftRows181[31]'(by decide), liftRows180[23]'(by decide), liftRows181[23]'(by decide), liftRows181[7]'(by decide), liftRows182[7]'(by decide), liftRows180[10]'(by decide), liftRows181[10]'(by decide), liftRows180[26]'(by decide), liftRows181[26]'(by decide), liftRows180[18]'(by decide), liftRows181[18]'(by decide), liftRows181[2]'(by decide), liftRows182[2]'(by decide), liftRows180[14]'(by decide), liftRows181[14]'(by decide), liftRows180[30]'(by decide), liftRows181[30]'(by decide), liftRows180[22]'(by decide), liftRows181[22]'(by decide), liftRows181[6]'(by decide), liftRows182[6]'(by decide), liftRows180[12]'(by decide), liftRows181[12]'(by decide), liftRows180[28]'(by decide), liftRows181[28]'(by decide), liftRows180[20]'(by decide), liftRows181[20]'(by decide), liftRows181[4]'(by decide), liftRows182[4]'(by decide), liftRows180[16]'(by decide), liftRows181[16]'(by decide), liftRows181[0]'(by decide), liftRows182[0]'(by decide), liftRows180[24]'(by decide), liftRows181[24]'(by decide), liftRows181[8]'(by decide), liftRows182[8]'(by decide), liftRows180[9]'(by decide)]

private theorem alignedRows562 :
    localRows562.map (fun row => row.record.core) = localKeys562 := by rfl

private def localPlan562 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[34]'(by decide), batch1[0]'(by decide), batch1[31]'(by decide), batch1[33]'(by decide), batch3[54]'(by decide), batch10[2]'(by decide),
  batch17[60]'(by decide), batch18[40]'(by decide), batch19[18]'(by decide), batch21[45]'(by decide), batch22[57]'(by decide), batch23[44]'(by decide),
  batch24[25]'(by decide), batch24[62]'(by decide), batch26[27]'(by decide), batch27[8]'(by decide), batch27[63]'(by decide), batch28[39]'(by decide),
  batch29[24]'(by decide), batch29[48]'(by decide), batch30[13]'(by decide), batch33[52]'(by decide), batch34[24]'(by decide), batch35[5]'(by decide),
  batch35[60]'(by decide), batch36[33]'(by decide), batch39[9]'(by decide), batch39[35]'(by decide), batch40[40]'(by decide), batch40[43]'(by decide),
  batch40[63]'(by decide), batch79[56]'(by decide), batch80[45]'(by decide), batch85[0]'(by decide), batch88[27]'(by decide), batch88[56]'(by decide),
  batch98[18]'(by decide)
]
  ears := #[]
  accepted := localKeys562.contains
  exactCore := true

private def localIndex562 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨26699799478807, 3, [0, 4, 8], 17⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17901559763479, 2, [0, 3, 4, 5, 9], 26⟩, ⟨17901659640343, 3, [0, 6, 8, 9], 30⟩,
  ⟨17905854206487, 2, [0, 4, 5, 7, 9], 21⟩, ⟨17905887498775, 2, [0, 3, 6, 7, 9], 21⟩, ⟨17908001427991, 3, [0, 7, 9], 23⟩, ⟨17918739108375, 3, [0, 4, 7, 9], 31⟩, ⟨18038997938711, 3, [0, 3, 4, 6], 33⟩, ⟨18038998454807, 3, [0, 3, 5, 9], 49⟩,
  ⟨18039014707735, 3, [0, 6, 8], 26⟩, ⟨18039065039383, 3, [0, 3, 4, 6], 30⟩, ⟨18043292897815, 3, [0, 7, 9], 21⟩, ⟨18056177799703, 3, [0, 3, 6, 7], 21⟩, ⟨18451315053079, 2, [0, 1, 4, 5, 6], 18⟩, ⟨18451348345367, 2, [0, 4, 6, 8, 9], 18⟩,
  ⟨18453462274583, 3, [0, 4, 9], 28⟩, ⟨18459904725527, 3, [4, 6, 7], 20⟩, ⟨18588753744407, 2, [0, 1, 3, 4, 6], 18⟩, ⟨20100582494743, 2, [0, 1, 4, 8, 9], 16⟩, ⟨20100615782935, 3, [0, 2, 8, 9], 18⟩, ⟨20102729716247, 3, [0, 4, 6], 24⟩,
  ⟨20238021186071, 3, [3, 4, 6], 14⟩, ⟨21208683790871, 3, [0, 3, 6], 18⟩, ⟨26697652261399, 3, [4, 8, 9], 15⟩, ⟨26697685553687, 3, [6, 8, 9], 16⟩, ⟨27797163627031, 3, [3, 6, 8], 15⟩, ⟨27797163885079, 3, [4, 7, 8], 16⟩,
  ⟨31095732060695, 3, [0, 7, 8], 19⟩, ⟨20246611120663, 3, [4, 6, 7], 23⟩, ⟨21337532813847, 3, [0, 4, 5, 6], 20⟩, ⟨24636067697175, 3, [4, 7, 8], 23⟩, ⟨29034114208279, 3, [0, 4, 8, 9], 17⟩, ⟨31233137459735, 3, [0, 2, 7, 8], 17⟩,
  ⟨27797163627031, 3, [0, 6, 8], 24⟩
]

private theorem localIndexSound562 : checkSeedIndex localPlan562 localIndex562 = true :=
  index_of_summary_map localPlan562 (by decide +kernel)

private def localTags562 : Array Nat :=
  #[
  3831295851486814617343983044943342565509482891107762189, 395581432873712311240616935085568846236222387294768332841, 393761588664027454427095319744403774275951679590655135777, 395294059268354776451623798654628167982467276698739474466,
  393665800384925236649567951909320337483493639512100831273, 4501768587252423567326138161372386170583356806797525024, 394048935961774308511583392693954164817671768873589215234, 392510489095813064920389288062182286767175646892859199503,
  393761585740823462169466966258698024479634386850111098903, 4118643150060188369397556847851211903877053527530213384, 4124607538375941276260608037429411276136205893467045935, 4501768496800599000376152045404252409645504909774028847,
  4501768587274724312524668784513997115821126217135493123, 4022860717232131899340382847367515201583621059244920835, 392510489095811684735078225814288919216210676587684626475, 4118643150060188369397556852764361717104158616109121579,
  4124572462336645334590571148994634568441491011229843503, 2394559359067359002638260666832807128288560567929733167, 394809232407110518022615423257660619680043793807268839450, 395671261148848969878377285671018312970651288045160955947,
  4124572462336645334590571144063351256448837618284630037, 394336249555313595915149831762659224742705582258222465071, 4501768496800599000376152045404177440928889905479225360, 4501768587252423567326138161372461379101452306943250434,
  392510489095811684735077902716935155905761868752893579300, 392606270067117183314319051672317644555674016437381300267, 3831295851486814617343983044943417663352479467223126037, 4118643150061575721828411804776870009222735570020204585,
  3927078284404074089276328039492297861392078077023223855, 4501768496800599021545468004006193816925525458438258730, 3735507572652208844834068154127563309555868110353534979, 4022860808153660807850839927266808874423839161275973672,
  3831295851488197546068044652909583994655632768583532587, 4118643150061575721688219789596429220530554400102023209, 392707986286955423496238114542465626261970264542247321647, 4106
]

private theorem localCoverage562 :
    indexedCliqueCoverage localPlan562 localIndex562 18038997930519 35113758650903 localTags562 = true := by decide +kernel

theorem localCovered562 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18038997930519 x) (upper : packedSubset x 35113758650903)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan562 localIndex562 localIndexSound562
    localCoverage562 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows562 kept (equal rfl ▸ correct) noClique

private def localKeys563 : List Nat := [18038997930551, 18038998192695, 18039031484983, 18039031747127, 18041145414199, 18041145676343, 18041178968631, 18041179230775, 18047587865143, 18047588127287, 18047621419575, 18047621681719, 18049735348791, 18049735610935, 18049768903223, 18049769165367, 19138509558327, 19138509820471, 19138543112759, 19138543374903, 19140657041975, 19140657304119, 19140690596407, 19140690858551, 19147099492919, 19147099755063, 19147133047351, 19147133309495, 19149246976567, 19149247238711, 19149280530999, 19149280793143, 22437044441655, 22437044703799, 22437077996087, 22437078258231, 22439191925303, 22439192187447, 22439225479735, 22439225741879, 22445634376247, 22445634638391, 22445667930679, 22445668192823, 22447781859895, 22447782122039, 22447815414327, 22447815676471, 23536556069431, 23536556331575, 23536589623863, 23536589886007, 23538703553079, 23538703815223, 23538737107511, 23538737369655, 23545146004023, 23545146266167, 23545179558455, 23545179820599, 23547293487671, 23547293749815, 23547327042103, 23547327304247]

private def localRows563 : List LiftReceipt := [liftRows182[9]'(by decide), liftRows183[9]'(by decide), liftRows182[25]'(by decide), liftRows183[25]'(by decide), liftRows182[17]'(by decide), liftRows183[17]'(by decide), liftRows183[1]'(by decide), liftRows184[1]'(by decide), liftRows182[13]'(by decide), liftRows183[13]'(by decide), liftRows182[29]'(by decide), liftRows183[29]'(by decide), liftRows182[21]'(by decide), liftRows183[21]'(by decide), liftRows183[5]'(by decide), liftRows184[5]'(by decide), liftRows182[11]'(by decide), liftRows183[11]'(by decide), liftRows182[27]'(by decide), liftRows183[27]'(by decide), liftRows182[19]'(by decide), liftRows183[19]'(by decide), liftRows183[3]'(by decide), liftRows184[3]'(by decide), liftRows182[15]'(by decide), liftRows183[15]'(by decide), liftRows182[31]'(by decide), liftRows183[31]'(by decide), liftRows182[23]'(by decide), liftRows183[23]'(by decide), liftRows183[7]'(by decide), liftRows184[7]'(by decide), liftRows182[10]'(by decide), liftRows183[10]'(by decide), liftRows182[26]'(by decide), liftRows183[26]'(by decide), liftRows182[18]'(by decide), liftRows183[18]'(by decide), liftRows183[2]'(by decide), liftRows184[2]'(by decide), liftRows182[14]'(by decide), liftRows183[14]'(by decide), liftRows182[30]'(by decide), liftRows183[30]'(by decide), liftRows182[22]'(by decide), liftRows183[22]'(by decide), liftRows183[6]'(by decide), liftRows184[6]'(by decide), liftRows182[12]'(by decide), liftRows183[12]'(by decide), liftRows182[28]'(by decide), liftRows183[28]'(by decide), liftRows182[20]'(by decide), liftRows183[20]'(by decide), liftRows183[4]'(by decide), liftRows184[4]'(by decide), liftRows182[16]'(by decide), liftRows183[16]'(by decide), liftRows183[0]'(by decide), liftRows184[0]'(by decide), liftRows182[24]'(by decide), liftRows183[24]'(by decide), liftRows183[8]'(by decide), liftRows184[8]'(by decide)]

private theorem alignedRows563 :
    localRows563.map (fun row => row.record.core) = localKeys563 := by rfl

private def localPlan563 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[34]'(by decide), batch1[0]'(by decide), batch1[31]'(by decide), batch1[33]'(by decide), batch3[28]'(by decide), batch10[2]'(by decide),
  batch17[56]'(by decide), batch18[40]'(by decide), batch19[18]'(by decide), batch21[45]'(by decide), batch22[57]'(by decide), batch24[25]'(by decide),
  batch24[62]'(by decide), batch27[8]'(by decide), batch27[34]'(by decide), batch27[63]'(by decide), batch28[39]'(by decide), batch33[52]'(by decide),
  batch34[24]'(by decide), batch35[5]'(by decide), batch35[31]'(by decide), batch38[61]'(by decide), batch63[39]'(by decide), batch70[2]'(by decide),
  batch79[17]'(by decide), batch94[48]'(by decide)
]
  ears := #[]
  accepted := localKeys563.contains
  exactCore := true

private def localIndex563 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨26699799478807, 3, [0, 4, 8], 17⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17901559501367, 2, [0, 3, 4, 5, 9], 26⟩, ⟨17901659640343, 3, [0, 6, 8, 9], 30⟩,
  ⟨17905854202423, 3, [0, 5, 7, 9], 39⟩, ⟨17905887498775, 2, [0, 3, 6, 7, 9], 21⟩, ⟨17908001427991, 3, [0, 7, 9], 23⟩, ⟨17918739108375, 3, [0, 4, 7, 9], 31⟩, ⟨18038997938711, 3, [0, 3, 4, 6], 33⟩, ⟨18039014707735, 3, [0, 6, 8], 26⟩,
  ⟨18039065039383, 3, [0, 3, 4, 6], 30⟩, ⟨18056177799703, 3, [0, 3, 6, 7], 21⟩, ⟨18451314790967, 3, [1, 4, 9], 21⟩, ⟨18451315053079, 2, [0, 1, 4, 5, 6], 18⟩, ⟨18451348345367, 2, [0, 4, 6, 8, 9], 18⟩, ⟨20100582494743, 2, [0, 1, 4, 8, 9], 16⟩,
  ⟨20100615782935, 3, [0, 2, 8, 9], 18⟩, ⟨20102729716247, 3, [0, 4, 6], 24⟩, ⟨20109172163127, 3, [4, 6, 7], 19⟩, ⟨26697651999287, 3, [0, 8, 9], 24⟩, ⟨17920886329911, 3, [0, 1, 7, 9], 27⟩, ⟨18043292897815, 3, [0, 7, 8, 9], 35⟩,
  ⟨20238021186103, 3, [0, 4, 8, 9], 25⟩, ⟨18039014707751, 3, [0, 4, 6, 8], 41⟩
]

private theorem localIndexSound563 : checkSeedIndex localPlan563 localIndex563 = true :=
  index_of_summary_map localPlan563 (by decide +kernel)

private def localTags563 : Array Nat :=
  #[
  3831295851486814617343983044943342565509482891107762189, 4118643150061576742628781895865446840009318956104548393, 3927078284404074089338635443342017375843916070023135279, 4501768496800599021540275707147658989296994962109038634,
  3735507572652208844922338151458187680326964338418716675, 4022860808109049789547504894706760463389534348754092072, 3831295851488201629446062951986870538988653961454485547, 4118643150061575041123485947719502275334595462856048681,
  2969248201083088082325018153961318181695667194374062127, 4501768587676137726098220001061564817763675675411152928, 393665813538483187786668807485875686656252836894924214293, 392606270067117183314319051672317644554526425519763886081,
  392420646296581560839990270418344917722928174485150961684, 4124571000835008003687652940378518540165800472977870855, 394144713919734831764201027394046051885161142600072495151, 4501768587274724312524668784513921888856005168569847822,
  393857368173181823825875457203190743537124333814635761667, 3160818821779622307883271846162133182898951022050742273, 393953151977126595656906234015652263237208782707540557858, 3262552580218719549203410380908317589916571199255216169,
  3933031071113952765517699075264285197565359101913333799, 3070986252994066702339660358022090852593551639917035562, 394330327550591307939689825156923278922722899600452223009, 393186894066858406177862334146843425292325002612673417233,
  393953125670097123700560245005871647446800879966828822562, 392899543845393262531918211313562336013898699115244159017, 4501768496800599000376152045404177440928872420400041984, 4501768587676137726098220001061639952500142905276174357,
  392606270067115802788725299406132050229735788139626172437, 392606270067117183314319051672317644555672890537474457643, 4118643150060188369397556847851211905022955642531287057, 4124598769366117290843098815314370238659550369740554287,
  4501768496800599000376152045404252409644941938345181231, 4501768587274724312524668784513997023587405848587735043, 1397220687320997533331003287304877338857475
]

private theorem localCoverage563 :
    indexedCliqueCoverage localPlan563 localIndex563 18038997930551 35113758650935 localTags563 = true := by decide +kernel

theorem localCovered563 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18038997930551 x) (upper : packedSubset x 35113758650935)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan563 localIndex563 localIndexSound563
    localCoverage563 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows563 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8

namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys564 : List Nat := [18038997930511]

private def localRows564 : List LiftReceipt := [liftRows184[9]'(by decide)]

private theorem alignedRows564 :
    localRows564.map (fun row => row.record.core) = localKeys564 := by rfl

private def localPlan564 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch8[5]'(by decide), batch22[44]'(by decide), batch22[45]'(by decide), batch22[56]'(by decide), batch23[34]'(by decide), batch23[43]'(by decide),
  batch24[24]'(by decide), batch24[45]'(by decide), batch24[61]'(by decide), batch26[11]'(by decide), batch26[26]'(by decide), batch26[46]'(by decide),
  batch27[7]'(by decide), batch30[12]'(by decide), batch32[56]'(by decide), batch35[59]'(by decide), batch38[8]'(by decide), batch40[12]'(by decide)
]
  ears := #[]
  accepted := localKeys564.contains
  exactCore := true

private def localIndex564 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901592535567, 2, [0, 1, 3, 4, 6], 24⟩, ⟨18038997930527, 3, [0, 2, 4], 35⟩, ⟨18038997930543, 2, [0, 2, 4, 8, 9], 29⟩, ⟨18038997938703, 3, [0, 2, 4, 6], 24⟩, ⟨18038998192655, 2, [0, 1, 2, 4], 27⟩, ⟨17764120547855, 3, [3, 5, 9], 33⟩,
  ⟨18039014707727, 3, [6, 7, 8], 30⟩, ⟨18039031484943, 2, [0, 2, 3, 6, 8], 24⟩, ⟨18039065039375, 3, [3, 4, 6], 30⟩, ⟨18041145414159, 2, [0, 2, 4, 6], 22⟩, ⟨17768414990863, 3, [3, 7, 9], 24⟩, ⟨18047587865103, 3, [4, 6, 7], 32⟩,
  ⟨18056177799695, 2, [2, 4, 7, 9], 19⟩, ⟨18313875837455, 3, [2, 4, 8], 24⟩, ⟨18863631651343, 3, [1, 3, 8], 21⟩, ⟨20238021186063, 3, [2, 4, 6], 15⟩, ⟨22437044441615, 3, [4, 8, 9], 19⟩, ⟨26560213045775, 3, [6, 7, 8], 15⟩
]

private theorem localIndexSound564 : checkSeedIndex localPlan564 localIndex564 = true :=
  index_of_summary_map localPlan564 (by decide +kernel)

private def localTags564 : Array Nat :=
  #[
  3256601254607680139049144342970379946981235082668605444, 393665801846336282987969899113321056862912991508740702247, 1819864853242165808814489201825255513312823228400144397, 1394158135632451584722007205479153432854552
]

private theorem localCoverage564 :
    indexedCliqueCoverage localPlan564 localIndex564 18038997930511 35113758650943 localTags564 = true := by decide +kernel

theorem localCovered564 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18038997930511 x) (upper : packedSubset x 35113758650943)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan564 localIndex564 localIndexSound564
    localCoverage564 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows564 kept (equal rfl ▸ correct) noClique

private def localKeys565 : List Nat := [18038997930775, 18038997930791, 18038997930807, 18039031485223, 18039065039655, 18047587865383, 18047621419815, 18056177799975, 19138509558551, 19138509558567, 19138509558583, 20238021186343, 22437044441895, 26835090952999, 26835158061863]

private def localRows565 : List LiftReceipt := [liftRows184[21]'(by decide), liftRows184[10]'(by decide), liftRows184[23]'(by decide), liftRows184[19]'(by decide), liftRows184[17]'(by decide), liftRows184[16]'(by decide), liftRows184[20]'(by decide), liftRows184[15]'(by decide), liftRows184[22]'(by decide), liftRows184[14]'(by decide), liftRows184[24]'(by decide), liftRows184[13]'(by decide), liftRows184[12]'(by decide), liftRows184[11]'(by decide), liftRows184[18]'(by decide)]

private theorem alignedRows565 :
    localRows565.map (fun row => row.record.core) = localKeys565 := by rfl

private def localPlan565 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch3[28]'(by decide), batch15[20]'(by decide), batch17[43]'(by decide), batch22[48]'(by decide), batch22[57]'(by decide), batch23[31]'(by decide),
  batch23[32]'(by decide), batch23[44]'(by decide), batch23[45]'(by decide), batch24[20]'(by decide), batch24[26]'(by decide), batch24[58]'(by decide),
  batch24[62]'(by decide), batch25[5]'(by decide), batch25[6]'(by decide), batch26[7]'(by decide), batch26[8]'(by decide), batch26[32]'(by decide),
  batch26[40]'(by decide), batch26[44]'(by decide), batch26[53]'(by decide), batch27[4]'(by decide), batch27[20]'(by decide), batch27[21]'(by decide),
  batch27[34]'(by decide), batch27[36]'(by decide), batch35[58]'(by decide), batch36[5]'(by decide), batch38[16]'(by decide), batch38[61]'(by decide),
  batch38[62]'(by decide), batch40[10]'(by decide), batch40[29]'(by decide), batch41[1]'(by decide), batch66[49]'(by decide), batch66[55]'(by decide),
  batch66[61]'(by decide), batch67[1]'(by decide), batch67[27]'(by decide), batch70[5]'(by decide), batch71[1]'(by decide), batch71[13]'(by decide),
  batch71[47]'(by decide), batch71[50]'(by decide), batch72[22]'(by decide), batch73[44]'(by decide), batch77[2]'(by decide), batch77[15]'(by decide),
  batch77[20]'(by decide), batch77[53]'(by decide), batch77[56]'(by decide), batch78[35]'(by decide), batch79[36]'(by decide), batch79[54]'(by decide),
  batch80[0]'(by decide), batch80[45]'(by decide), batch80[58]'(by decide), batch83[11]'(by decide), batch83[34]'(by decide), batch83[55]'(by decide),
  batch83[58]'(by decide), batch84[41]'(by decide), batch84[62]'(by decide), batch87[10]'(by decide), batch87[23]'(by decide), batch88[5]'(by decide),
  batch88[26]'(by decide), batch94[48]'(by decide), batch96[6]'(by decide)
]
  ears := #[]
  accepted := localKeys565.contains
  exactCore := true

private def localIndex565 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901559501367, 2, [0, 3, 4, 5, 9], 26⟩, ⟨17903706456887, 3, [0, 3, 4, 9], 29⟩, ⟨17905853944599, 3, [0, 3, 7, 9], 29⟩, ⟨18038997930767, 3, [2, 4, 8], 33⟩, ⟨18038997938711, 3, [0, 3, 4, 6], 33⟩, ⟨18038998188823, 2, [0, 2, 3, 5, 9], 27⟩,
  ⟨18038998188839, 3, [0, 1, 3, 5], 19⟩, ⟨18038998454807, 3, [0, 3, 5, 9], 49⟩, ⟨17764120547879, 3, [0, 3, 4, 5], 19⟩, ⟨18039014703895, 2, [0, 2, 3, 6, 9], 25⟩, ⟨18039014707751, 3, [0, 6, 8], 26⟩, ⟨18039065035543, 3, [0, 5, 6], 24⟩,
  ⟨18039065039383, 3, [0, 3, 4, 6], 30⟩, ⟨17764187390503, 2, [0, 2, 4, 5, 6], 23⟩, ⟨18039065559591, 3, [3, 4, 5, 6], 30⟩, ⟨18041145410327, 2, [0, 3, 4, 5, 9], 22⟩, ⟨18041145410343, 2, [0, 3, 4, 5, 9], 22⟩, ⟨18043293155879, 3, [0, 7, 8, 9], 35⟩,
  ⟨18043360002599, 3, [0, 3, 6], 24⟩, ⟨18047587861271, 3, [0, 3, 7], 21⟩, ⟨17772710478375, 3, [5, 6, 7, 9], 25⟩, ⟨18056177795863, 3, [0, 7, 8, 9], 23⟩, ⟨17781333443111, 3, [5, 7, 8, 9], 25⟩, ⟨18056244904487, 2, [0, 6, 7, 8, 9], 19⟩,
  ⟨18451314790967, 3, [1, 4, 9], 21⟩, ⟨18451314791191, 3, [0, 4, 6], 19⟩, ⟨20238021182231, 3, [3, 4, 8], 17⟩, ⟨19963176829479, 3, [0, 1, 8, 9], 18⟩, ⟨22162233639463, 2, [0, 1, 6, 7, 8], 15⟩, ⟨26697651999287, 3, [0, 8, 9], 24⟩,
  ⟨26697651999511, 3, [0, 6, 8], 15⟩, ⟨26835090948887, 2, [0, 2, 3, 8, 9], 14⟩, ⟨26568802976295, 2, [0, 1, 6, 8, 9], 14⟩, ⟨31233137459751, 3, [0, 1, 7, 8], 17⟩, ⟨18039031481143, 3, [0, 2, 3, 9], 27⟩, ⟨18039031485207, 3, [0, 3, 9], 25⟩,
  ⟨17764153836327, 3, [3, 5, 6, 7], 27⟩, ⟨17764154102311, 3, [3, 5, 7, 8], 35⟩, ⟨17764220686887, 3, [0, 3, 4, 6], 25⟩, ⟨18043292898087, 3, [0, 3, 5, 9], 25⟩, ⟨17772710216487, 2, [3, 4, 5, 7, 9], 21⟩, ⟨18047654973991, 3, [0, 3, 4, 6], 22⟩,
  ⟨18056178058023, 3, [0, 3, 5, 7], 23⟩, ⟨18056178324007, 3, [0, 3, 5, 7], 23⟩, ⟨18064767734311, 3, [0, 3, 6, 7], 19⟩, ⟨18313875837735, 2, [0, 1, 3, 5, 6], 19⟩, ⟨19138510078759, 3, [0, 1, 3, 5], 27⟩, ⟨19138543108903, 3, [0, 3, 5, 8], 24⟩,
  ⟨19138576663335, 2, [0, 1, 3, 5, 6], 18⟩, ⟨19147099489063, 3, [0, 3, 7, 8], 28⟩, ⟨19155689423399, 3, [0, 3, 7, 8], 19⟩, ⟨20100582232887, 3, [0, 4, 8, 9], 25⟩, ⟨20238088291111, 3, [0, 1, 3, 6], 21⟩, ⟨19971733209895, 3, [3, 4, 6, 7], 21⟩,
  ⟨20255201051431, 3, [0, 1, 3, 7], 21⟩, ⟨21337532813847, 3, [0, 4, 5, 6], 20⟩, ⟨22299605488439, 3, [0, 3, 4, 7], 21⟩, ⟨22437044437783, 3, [0, 2, 3, 9], 31⟩, ⟨22437077992231, 3, [0, 3, 5, 8], 24⟩, ⟨22445634372391, 3, [0, 1, 3, 7], 16⟩,
  ⟨22454224310823, 3, [0, 3, 7, 8], 19⟩, ⟨23536556065575, 3, [0, 3, 5, 8], 17⟩, ⟨24361189786407, 3, [0, 1, 7, 8], 21⟩, ⟨26560246600231, 3, [0, 3, 6, 8], 20⟩, ⟨26577392911143, 2, [0, 1, 7, 8, 9], 15⟩, ⟨27659724673575, 3, [0, 3, 8], 26⟩,
  ⟨29034114204455, 3, [0, 1, 3, 8], 22⟩, ⟨18039014707751, 3, [0, 4, 6, 8], 41⟩, ⟨18047587861271, 3, [0, 2, 3, 9], 39⟩
]

private theorem localIndexSound565 : checkSeedIndex localPlan565 localIndex565 = true :=
  index_of_summary_map localPlan565 (by decide +kernel)

private def localTags565 : Array Nat :=
  #[
  3065036388862362857052744223633632370145961114645823491, 395479699206239346099590188705570520679902247849065316385, 58624029993220050160218186774936300221492410261011365930, 396635061648690740886387530554563727601212551657253441581,
  397401283112204317503765530198146232547417466473900605474, 3160818821781012722975177076635085979538076507283722289, 396635058725642853823792974451726413867967846403711369250, 3927078284404074068174510350563953651094895583885332503,
  3831295851488204692148328661443501082100150958209826858, 393857397403639677740004498525012048251908016595201032233, 396635000173942206811960515832990840926438271557053321254, 2969248110027757063384225814120165581548935046795366443,
  395772978830545654210342754538482844858368016247662116896, 396730778222265352650417633718739829212940573527271542851, 1724076483106950765495216828324204183852440850333831213, 4022860717232131899340382847367440085295850725666455571,
  397592881591729067357993355841193766822674844524900974635, 1251144875123343658421060082117281852187995471810465817, 3927078284404074068174510350563953649944489787382759442, 397688621550000298375219440354872913311661943376690479146,
  392707976056443963200936133358882008359116918570324856883, 4099
]

private theorem localCoverage565 :
    indexedCliqueCoverage localPlan565 localIndex565 18038997930759 35113758651199 localTags565 = true := by decide +kernel

theorem localCovered565 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18038997930759 x) (upper : packedSubset x 35113758651199)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan565 localIndex565 localIndexSound565
    localCoverage565 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows565 kept (equal rfl ▸ correct) noClique

private def localKeys566 : List Nat := [18038997930647, 18038997930663, 18038997930679, 18038997930903, 18038997930919, 19138509558423, 19138509558439, 19138509558455]

private def localRows566 : List LiftReceipt := [liftRows184[27]'(by decide), liftRows184[25]'(by decide), liftRows184[29]'(by decide), liftRows185[0]'(by decide), liftRows184[31]'(by decide), liftRows184[28]'(by decide), liftRows184[26]'(by decide), liftRows184[30]'(by decide)]

private theorem alignedRows566 :
    localRows566.map (fun row => row.record.core) = localKeys566 := by rfl

private def localPlan566 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch1[46]'(by decide), batch1[50]'(by decide), batch2[58]'(by decide), batch2[60]'(by decide), batch3[2]'(by decide), batch3[28]'(by decide),
  batch3[30]'(by decide), batch6[48]'(by decide), batch6[50]'(by decide), batch6[57]'(by decide), batch8[60]'(by decide), batch15[17]'(by decide),
  batch15[22]'(by decide), batch15[32]'(by decide), batch17[42]'(by decide), batch19[28]'(by decide), batch21[23]'(by decide), batch22[47]'(by decide),
  batch22[57]'(by decide), batch24[26]'(by decide), batch24[62]'(by decide), batch26[8]'(by decide), batch27[4]'(by decide), batch27[8]'(by decide),
  batch27[28]'(by decide), batch27[30]'(by decide), batch27[35]'(by decide), batch36[37]'(by decide), batch38[54]'(by decide), batch38[56]'(by decide),
  batch46[60]'(by decide), batch47[0]'(by decide), batch64[40]'(by decide), batch65[18]'(by decide), batch65[30]'(by decide), batch66[53]'(by decide),
  batch66[54]'(by decide), batch67[13]'(by decide), batch69[37]'(by decide), batch70[4]'(by decide), batch70[54]'(by decide), batch70[56]'(by decide),
  batch71[38]'(by decide), batch73[42]'(by decide), batch79[16]'(by decide), batch79[17]'(by decide), batch79[18]'(by decide), batch83[11]'(by decide),
  batch83[12]'(by decide), batch83[14]'(by decide), batch86[57]'(by decide), batch86[58]'(by decide), batch94[48]'(by decide), batch94[58]'(by decide),
  batch94[62]'(by decide), batch96[6]'(by decide), batch96[7]'(by decide), batch97[3]'(by decide)
]
  ears := #[]
  accepted := localKeys566.contains
  exactCore := true

private def localIndex566 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901558981303, 2, [0, 3, 4, 5, 6], 28⟩, ⟨17901558981527, 2, [0, 3, 4, 5, 6], 28⟩, ⟨17901559235255, 2, [0, 1, 3, 5, 9], 27⟩, ⟨17901559235479, 3, [0, 3, 5, 9], 35⟩, ⟨17901559239319, 2, [0, 3, 4, 5, 9], 27⟩, ⟨17901559501367, 2, [0, 3, 4, 5, 9], 26⟩,
  ⟨17901559501463, 3, [0, 3, 5, 9], 33⟩, ⟨17901575750327, 2, [0, 3, 4, 5, 8], 25⟩, ⟨17901575750551, 3, [0, 3, 8, 9], 35⟩, ⟨17901575754391, 3, [0, 8, 9], 28⟩, ⟨17901626081975, 2, [0, 3, 4, 5, 6], 23⟩, ⟨17903706456759, 2, [0, 3, 4, 5, 9], 22⟩,
  ⟨17903706456983, 3, [0, 3, 7, 9], 35⟩, ⟨17903706460823, 3, [0, 7, 9], 23⟩, ⟨17905853944471, 3, [0, 3, 7, 9], 31⟩, ⟨17910148907703, 3, [0, 1, 3, 9], 29⟩, ⟨17918738842295, 3, [0, 1, 3, 9], 25⟩, ⟨18038997930639, 3, [2, 4, 9], 33⟩,
  ⟨18038997938711, 3, [0, 3, 4, 6], 33⟩, ⟨18039014707751, 3, [0, 6, 8], 26⟩, ⟨18039065039383, 3, [0, 3, 4, 6], 30⟩, ⟨18041145410343, 2, [0, 3, 4, 5, 9], 22⟩, ⟨18056177795863, 3, [0, 7, 8, 9], 23⟩, ⟨18056177799703, 3, [0, 3, 6, 7], 21⟩,
  ⟨18451314786999, 3, [1, 3, 8], 23⟩, ⟨18451314787223, 3, [1, 3, 8], 21⟩, ⟨18451314791063, 3, [0, 4, 9], 19⟩, ⟨22299605484215, 3, [0, 1, 3, 9], 25⟩, ⟨26697651995319, 2, [0, 1, 3, 8, 9], 14⟩, ⟨26697651995543, 3, [0, 3, 8, 9], 17⟩,
  ⟨17901592531639, 3, [0, 3, 6, 9], 39⟩, ⟨17901592531863, 3, [0, 3, 6, 9], 29⟩, ⟨18038997934759, 3, [0, 3, 4], 39⟩, ⟨18038998188711, 2, [0, 1, 3, 5, 9], 28⟩, ⟨17764120548007, 3, [0, 3, 4, 5], 37⟩, ⟨18039031485079, 3, [0, 3, 8, 9], 36⟩,
  ⟨18039031485095, 3, [0, 3, 9], 25⟩, ⟨18039065035431, 3, [0, 5, 6], 24⟩, ⟨18041145414279, 3, [0, 3, 7, 9], 31⟩, ⟨18043292897959, 3, [0, 3, 9], 25⟩, ⟨18047587861159, 3, [0, 3, 7], 21⟩, ⟨18047587865239, 3, [0, 3, 6, 9], 21⟩,
  ⟨18056177795751, 3, [0, 7, 8, 9], 23⟩, ⟨18588753740455, 3, [2, 3, 8], 21⟩, ⟨20238021182119, 3, [3, 4, 8], 17⟩, ⟨20238021186103, 3, [0, 4, 8, 9], 25⟩, ⟨20238021186199, 3, [3, 4, 6], 21⟩, ⟨22437044437783, 3, [0, 2, 3, 9], 31⟩,
  ⟨22437044437671, 3, [0, 1, 3, 9], 31⟩, ⟨22437044441751, 3, [0, 3, 8, 9], 21⟩, ⟨26835090948775, 2, [0, 1, 3, 8, 9], 15⟩, ⟨26835090952855, 2, [0, 3, 4, 8, 9], 15⟩, ⟨18039014707751, 3, [0, 4, 6, 8], 41⟩, ⟨18039031485095, 3, [0, 3, 8, 9], 45⟩,
  ⟨18039065035431, 3, [0, 1, 3, 9], 30⟩, ⟨18047587861271, 3, [0, 2, 3, 9], 39⟩, ⟨18047587861159, 3, [0, 1, 3, 9], 39⟩, ⟨20238021182119, 3, [1, 3, 6], 21⟩
]

private theorem localIndexSound566 : checkSeedIndex localPlan566 localIndex566 = true :=
  index_of_summary_map localPlan566 (by decide +kernel)

private def localTags566 : Array Nat :=
  #[
  2969248110027757063383897408405694610333386579583893512, 396539277754292746948517810266553538158802788832036061216, 395964578772731687312952907270542397738556106523890286633, 2394559359065967566777140795232151559750567589035905061,
  397203756689713469363800340487582977779448073685680717850, 396251898302305635107829598339777300157869338154813493297, 2298771080231360433298721715922632122248066954196488206, 4501768496800599000376152045404177440928872420400037913,
  393857375481628028790845346585897772032102115188221349916, 383128361445743026708059958855324052615565749422788623, 3256601254607680139049144342970379946981235082671292421, 396347708424697865519837796935870806877558516396738478119,
  1724076483108318700433700749347966571380520339762516024, 4022860717232131899340382847367440085295850725666455571, 394240481828133539461320908362391287237365243720288370731, 325865526792960614716857689575455
]

private theorem localCoverage566 :
    indexedCliqueCoverage localPlan566 localIndex566 18038997930631 35113758651327 localTags566 = true := by decide +kernel

theorem localCovered566 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18038997930631 x) (upper : packedSubset x 35113758651327)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan566 localIndex566 localIndexSound566
    localCoverage566 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows566 kept (equal rfl ▸ correct) noClique

private def localKeys567 : List Nat := [18038997930583, 18038997930599, 18038997930615, 18038997930711, 18038997930727, 18038997930743, 18038997930839, 18038997930855, 18038997930871, 19138509558359, 19138509558375, 19138509558391, 19138509558487, 19138509558503, 19138509558519, 19138509558615, 19138509558631, 19138509558647]

private def localRows567 : List LiftReceipt := [liftRows185[3]'(by decide), liftRows185[1]'(by decide), liftRows185[5]'(by decide), liftRows185[15]'(by decide), liftRows185[13]'(by decide), liftRows185[17]'(by decide), liftRows185[9]'(by decide), liftRows185[7]'(by decide), liftRows185[11]'(by decide), liftRows185[4]'(by decide), liftRows185[2]'(by decide), liftRows185[6]'(by decide), liftRows185[16]'(by decide), liftRows185[14]'(by decide), liftRows185[18]'(by decide), liftRows185[10]'(by decide), liftRows185[8]'(by decide), liftRows185[12]'(by decide)]

private theorem alignedRows567 :
    localRows567.map (fun row => row.record.core) = localKeys567 := by rfl

private def localPlan567 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch1[46]'(by decide), batch1[47]'(by decide), batch2[58]'(by decide), batch2[59]'(by decide), batch3[28]'(by decide), batch3[30]'(by decide),
  batch6[48]'(by decide), batch6[49]'(by decide), batch6[57]'(by decide), batch8[5]'(by decide), batch8[60]'(by decide), batch8[61]'(by decide),
  batch15[17]'(by decide), batch15[18]'(by decide), batch15[20]'(by decide), batch17[42]'(by decide), batch17[43]'(by decide), batch19[28]'(by decide),
  batch19[29]'(by decide), batch21[23]'(by decide), batch21[24]'(by decide), batch22[32]'(by decide), batch22[33]'(by decide), batch22[36]'(by decide),
  batch22[46]'(by decide), batch22[47]'(by decide), batch22[52]'(by decide), batch22[56]'(by decide), batch22[57]'(by decide), batch23[28]'(by decide),
  batch23[29]'(by decide), batch23[39]'(by decide), batch23[43]'(by decide), batch23[44]'(by decide), batch24[18]'(by decide), batch24[19]'(by decide),
  batch24[20]'(by decide), batch24[41]'(by decide), batch24[45]'(by decide), batch24[57]'(by decide), batch24[61]'(by decide), batch26[6]'(by decide),
  batch26[7]'(by decide), batch26[8]'(by decide), batch26[26]'(by decide), batch26[43]'(by decide), batch26[46]'(by decide), batch27[2]'(by decide),
  batch27[3]'(by decide), batch27[28]'(by decide), batch27[29]'(by decide), batch30[8]'(by decide), batch30[12]'(by decide), batch32[56]'(by decide),
  batch35[57]'(by decide), batch36[37]'(by decide), batch36[38]'(by decide), batch38[54]'(by decide), batch38[55]'(by decide), batch40[9]'(by decide),
  batch46[61]'(by decide), batch59[56]'(by decide), batch69[36]'(by decide), batch70[0]'(by decide), batch70[2]'(by decide), batch70[3]'(by decide),
  batch78[35]'(by decide), batch78[37]'(by decide), batch79[17]'(by decide), batch79[18]'(by decide), batch80[45]'(by decide), batch80[58]'(by decide),
  batch83[10]'(by decide), batch83[11]'(by decide), batch83[13]'(by decide), batch94[48]'(by decide), batch97[1]'(by decide), batch97[2]'(by decide)
]
  ears := #[]
  accepted := localKeys567.contains
  exactCore := true

private def localIndex567 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901558981303, 2, [0, 3, 4, 5, 6], 28⟩, ⟨17901558981335, 3, [1, 4, 9], 33⟩, ⟨17901559235255, 2, [0, 1, 3, 5, 9], 27⟩, ⟨17901559235159, 3, [0, 3, 5, 9], 44⟩, ⟨17901559501367, 2, [0, 3, 4, 5, 9], 26⟩, ⟨17901559501463, 3, [0, 3, 5, 9], 33⟩,
  ⟨17901575750327, 2, [0, 3, 4, 5, 8], 25⟩, ⟨17901575750231, 3, [3, 5, 8], 26⟩, ⟨17901575754391, 3, [0, 8, 9], 28⟩, ⟨17901592535567, 2, [0, 1, 3, 4, 6], 24⟩, ⟨17901626081975, 2, [0, 3, 4, 5, 6], 23⟩, ⟨17901626081879, 2, [0, 1, 3, 5, 6], 23⟩,
  ⟨17903706456759, 2, [0, 3, 4, 5, 9], 22⟩, ⟨17903706456791, 2, [0, 2, 3, 7, 9], 22⟩, ⟨17903706456887, 3, [0, 3, 4, 9], 29⟩, ⟨17905853944471, 3, [0, 3, 7, 9], 31⟩, ⟨17905853944599, 3, [0, 3, 7, 9], 29⟩, ⟨17910148907703, 3, [0, 1, 3, 9], 29⟩,
  ⟨17910148907735, 3, [0, 2, 3, 9], 29⟩, ⟨17918738842295, 3, [0, 1, 3, 9], 25⟩, ⟨17918738842199, 3, [0, 2, 3, 9], 25⟩, ⟨18038997926495, 3, [0, 2, 8], 33⟩, ⟨18038997926511, 3, [2, 3, 8], 33⟩, ⟨18038997926735, 3, [1, 2, 8, 9], 35⟩,
  ⟨18038997930575, 3, [2, 3, 6], 17⟩, ⟨18038997930639, 3, [2, 4, 9], 33⟩, ⟨18038997934695, 2, [2, 3, 4, 8], 28⟩, ⟨18038997938703, 3, [0, 2, 4, 6], 24⟩, ⟨18038997938711, 3, [0, 3, 4, 6], 33⟩, ⟨18038998188623, 2, [0, 1, 2, 3, 5], 27⟩,
  ⟨17764120281703, 3, [0, 3, 5, 9], 44⟩, ⟨18038998450791, 3, [0, 3, 8, 9], 35⟩, ⟨17764120547855, 3, [3, 5, 9], 33⟩, ⟨18038998454807, 3, [0, 3, 5, 9], 49⟩, ⟨18039014703695, 3, [1, 2, 8, 9], 40⟩, ⟨17764136796775, 3, [3, 5, 8], 26⟩,
  ⟨18039014703895, 2, [0, 2, 3, 6, 9], 25⟩, ⟨18039031480935, 3, [0, 3, 8, 9], 35⟩, ⟨18039031484943, 2, [0, 2, 3, 6, 8], 24⟩, ⟨17764187128423, 2, [0, 2, 3, 5, 6], 23⟩, ⟨18039065039375, 3, [3, 4, 6], 30⟩, ⟨18041145410127, 3, [2, 3, 5, 9], 24⟩,
  ⟨18041145410327, 2, [0, 3, 4, 5, 9], 22⟩, ⟨18041145410343, 2, [0, 3, 4, 5, 9], 22⟩, ⟨17768414990863, 3, [3, 7, 9], 24⟩, ⟨18047587861095, 3, [0, 3, 9], 23⟩, ⟨18047587865103, 3, [4, 6, 7], 32⟩, ⟨18056177795663, 2, [1, 2, 7, 8, 9], 19⟩,
  ⟨17781299888743, 3, [0, 1, 3, 9], 25⟩, ⟨18451314786999, 3, [1, 3, 8], 23⟩, ⟨18451314786903, 3, [2, 3, 8], 28⟩, ⟨18313875833447, 3, [1, 3, 8], 28⟩, ⟨18313875837455, 3, [2, 4, 8], 24⟩, ⟨18863631651343, 3, [1, 3, 8], 21⟩,
  ⟨20238021182055, 3, [3, 4, 8], 17⟩, ⟨22299605484215, 3, [0, 1, 3, 9], 25⟩, ⟨22299605484247, 3, [0, 2, 3, 9], 25⟩, ⟨26697651995319, 2, [0, 1, 3, 8, 9], 14⟩, ⟨26697651995223, 2, [0, 2, 3, 8, 9], 14⟩, ⟨26560213041767, 2, [0, 1, 3, 8, 9], 14⟩,
  ⟨17901592531543, 3, [0, 3, 8, 9], 36⟩, ⟨17910148911703, 3, [0, 3, 6, 9], 35⟩, ⟨18041145414215, 2, [0, 3, 7, 9], 23⟩, ⟨18043292894055, 3, [1, 3, 5, 9], 31⟩, ⟨18043292897815, 3, [0, 7, 8, 9], 35⟩, ⟨18043292897895, 2, [0, 1, 3, 5, 9], 22⟩,
  ⟨20100582232887, 3, [0, 4, 8, 9], 25⟩, ⟨20100582232663, 3, [3, 8, 9], 17⟩, ⟨20238021186103, 3, [0, 4, 8, 9], 25⟩, ⟨20238021186199, 3, [3, 4, 6], 21⟩, ⟨21337532813847, 3, [0, 4, 5, 6], 20⟩, ⟨22299605488439, 3, [0, 3, 4, 7], 21⟩,
  ⟨22437044437607, 3, [0, 3, 7], 19⟩, ⟨22437044437783, 3, [0, 2, 3, 9], 31⟩, ⟨22437044437591, 3, [0, 3, 7], 19⟩, ⟨18039014707751, 3, [0, 4, 6, 8], 41⟩, ⟨20238021182055, 3, [2, 3, 8], 21⟩, ⟨20238021182231, 3, [2, 3, 6], 21⟩
]

private theorem localIndexSound567 : checkSeedIndex localPlan567 localIndex567 = true :=
  index_of_summary_map localPlan567 (by decide +kernel)

private def localTags567 : Array Nat :=
  #[
  2490341791983227017628437837943083635804101224975302663, 399221160935915307160665333487603069770004100799092752415, 398550673767131107771151021359313307296680747669423460406, 2298771080231360411963575667251615335930805390217252926,
  4501768496800599000376152045404177440928872420400037913, 394240537366444606232301086406893220515643984338137780282, 1819864762099028008898696773308847493566741451317973053, 4118643150060188369397556847851211903877053527262560280,
  397113992812642215822529941745478299080037115663023210543, 478910794452206138902641362550976025328045091269185556, 3831295851486814617343983044943342565509482891107762189, 395102539800349357681469680061142411158627619618514341912,
  394432068616671016461541658413809357614261665103632072722, 2969248110027757063383897408405694610333386579583897621, 399604303912264527313691316817563963181286574072338120736, 396443518705403079290588322126533694698582426651640594473,
  2394559359065967566777140795224897949491803408447115303, 397874223488842295739332117311961238047281272051636043802, 398167513344418310239734934249782642311012937195036938313, 2298771080231360433350644605312459379467756137584660496,
  4501768496800599000376152045404177440928872420400037913, 394240537366355402230659863151511687252429568592514060346, 287354697783624946113170188997288958690683381638762541, 3160818821779622307883271846162057882137266168646664196,
  4022860809380216106959390686338266505442035842456944674, 395868797801918193480178007352711183159306358707220054059, 2969248110027757063383897408405693855175729740735516747, 398933813729087202898514318111086843734652412849956126752,
  393570019413598816149554554211181437970822361670971162665, 2490341791983227017628437842840517653186422372130623499, 397592881500742025586853753363886200829843151169907589151, 393761584279232637532135815561562353070130407880048316484,
  24181445831264160842625084166857223180300
]

private theorem localCoverage567 :
    indexedCliqueCoverage localPlan567 localIndex567 18038997930567 35113758651391 localTags567 = true := by decide +kernel

theorem localCovered567 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18038997930567 x) (upper : packedSubset x 35113758651391)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan567 localIndex567 localIndexSound567
    localCoverage567 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows567 kept (equal rfl ▸ correct) noClique

private def localKeys568 : List Nat := []

private def localRows568 : List LiftReceipt := []

private theorem alignedRows568 :
    localRows568.map (fun row => row.record.core) = localKeys568 := by rfl

private def localPlan568 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  
]
  ears := #[]
  accepted := localKeys568.contains
  exactCore := true

private def localIndex568 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound568 : checkSeedIndex localPlan568 localIndex568 = true :=
  index_of_summary_map localPlan568 (by decide +kernel)

private def localTags568 : Array Nat :=
  #[
  45
]

private theorem localCoverage568 :
    indexedCliqueCoverage localPlan568 localIndex568 18038997928455 35113758649343 localTags568 = true := by decide +kernel

theorem localCovered568 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18038997928455 x) (upper : packedSubset x 35113758649343)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan568 localIndex568 localIndexSound568
    localCoverage568 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows568 kept (equal rfl ▸ correct) noClique

private def localKeys569 : List Nat := [18038997932583, 18038998194727, 18039031487015, 18039031749159, 18041145416231, 18041145678375, 18041178970663, 18041179232807, 18047587867175, 18047588129319, 18047621421607, 18047621683751, 18049735350823, 18049735612967, 18049768905255, 18049769167399, 19138509560359, 19138509822503, 19138543114791, 19138543376935, 19140657044007, 19140657306151, 19140690598439, 19140690860583, 19147099494951, 19147099757095, 19147133049383, 19147133311527, 19149246978599, 19149247240743, 19149280533031, 19149280795175, 22437044443687, 22437044705831, 22437077998119, 22437078260263, 22439191927335, 22439192189479, 22439225481767, 22439225743911, 22445634378279, 22445634640423, 22445667932711, 22445668194855, 22447781861927, 22447782124071, 22447815416359, 22447815678503, 23536556071463, 23536556333607, 23536589625895, 23536589888039, 23538703555111, 23538703817255, 23538737109543, 23538737371687, 23545146006055, 23545146268199, 23545179560487, 23545179822631, 23547293489703, 23547293751847, 23547327044135, 23547327306279, 26835090954791]

private def localRows569 : List LiftReceipt := [liftRows185[19]'(by decide), liftRows186[20]'(by decide), liftRows186[4]'(by decide), liftRows187[4]'(by decide), liftRows185[28]'(by decide), liftRows186[28]'(by decide), liftRows186[12]'(by decide), liftRows187[12]'(by decide), liftRows185[24]'(by decide), liftRows186[24]'(by decide), liftRows186[8]'(by decide), liftRows187[8]'(by decide), liftRows186[0]'(by decide), liftRows187[0]'(by decide), liftRows186[16]'(by decide), liftRows187[16]'(by decide), liftRows185[22]'(by decide), liftRows186[22]'(by decide), liftRows186[6]'(by decide), liftRows187[6]'(by decide), liftRows185[30]'(by decide), liftRows186[30]'(by decide), liftRows186[14]'(by decide), liftRows187[14]'(by decide), liftRows185[26]'(by decide), liftRows186[26]'(by decide), liftRows186[10]'(by decide), liftRows187[10]'(by decide), liftRows186[2]'(by decide), liftRows187[2]'(by decide), liftRows186[18]'(by decide), liftRows187[18]'(by decide), liftRows185[21]'(by decide), liftRows186[21]'(by decide), liftRows186[5]'(by decide), liftRows187[5]'(by decide), liftRows185[29]'(by decide), liftRows186[29]'(by decide), liftRows186[13]'(by decide), liftRows187[13]'(by decide), liftRows185[25]'(by decide), liftRows186[25]'(by decide), liftRows186[9]'(by decide), liftRows187[9]'(by decide), liftRows186[1]'(by decide), liftRows187[1]'(by decide), liftRows186[17]'(by decide), liftRows187[17]'(by decide), liftRows185[23]'(by decide), liftRows186[23]'(by decide), liftRows186[7]'(by decide), liftRows187[7]'(by decide), liftRows185[31]'(by decide), liftRows186[31]'(by decide), liftRows186[15]'(by decide), liftRows187[15]'(by decide), liftRows185[27]'(by decide), liftRows186[27]'(by decide), liftRows186[11]'(by decide), liftRows187[11]'(by decide), liftRows186[3]'(by decide), liftRows187[3]'(by decide), liftRows186[19]'(by decide), liftRows187[19]'(by decide), liftRows185[20]'(by decide)]

private theorem alignedRows569 :
    localRows569.map (fun row => row.record.core) = localKeys569 := by rfl

private def localPlan569 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch7[22]'(by decide), batch24[26]'(by decide), batch25[5]'(by decide), batch26[32]'(by decide), batch27[20]'(by decide), batch36[1]'(by decide),
  batch36[5]'(by decide), batch36[10]'(by decide), batch40[25]'(by decide), batch40[29]'(by decide), batch41[1]'(by decide), batch64[42]'(by decide),
  batch65[31]'(by decide), batch67[14]'(by decide), batch70[6]'(by decide), batch71[39]'(by decide), batch72[4]'(by decide), batch72[25]'(by decide),
  batch73[45]'(by decide), batch87[10]'(by decide), batch87[53]'(by decide), batch88[5]'(by decide), batch98[2]'(by decide), batch99[11]'(by decide)
]
  ears := #[]
  accepted := localKeys569.contains
  exactCore := true

private def localIndex569 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901576014343, 2, [0, 1, 3, 4, 6], 25⟩, ⟨18039014707751, 3, [0, 6, 8], 26⟩, ⟨17764187390503, 2, [0, 2, 4, 5, 6], 23⟩, ⟨18043293155879, 3, [0, 7, 8, 9], 35⟩, ⟨17781333443111, 3, [5, 7, 8, 9], 25⟩, ⟨20238021444135, 3, [1, 4, 8], 21⟩,
  ⟨19963176829479, 3, [0, 1, 8, 9], 18⟩, ⟨20240168665639, 3, [0, 4, 9], 19⟩, ⟨26562360525351, 3, [0, 4, 8], 17⟩, ⟨26568802976295, 2, [0, 1, 6, 8, 9], 14⟩, ⟨31233137459751, 3, [0, 1, 7, 8], 17⟩, ⟨18038997936679, 3, [0, 3, 4, 6], 33⟩,
  ⟨18038998452775, 3, [0, 3, 5, 9], 49⟩, ⟨18039065037351, 3, [0, 3, 4, 6], 30⟩, ⟨18043292895783, 3, [0, 7, 8, 9], 35⟩, ⟨18056177797671, 3, [0, 3, 6, 7], 21⟩, ⟨17783447376423, 3, [0, 4, 7, 9], 31⟩, ⟨17789890085415, 3, [0, 2, 5, 7], 25⟩,
  ⟨18588753742375, 2, [0, 2, 3, 4, 6], 19⟩, ⟨26560246600231, 3, [0, 3, 6, 8], 20⟩, ⟨27797163624999, 3, [0, 6, 8], 17⟩, ⟨27659724673575, 3, [0, 3, 8], 26⟩, ⟨26697652259367, 3, [0, 8, 9], 26⟩, ⟨21346122744359, 3, [1, 6, 7], 21⟩
]

private theorem localIndexSound569 : checkSeedIndex localPlan569 localIndex569 = true :=
  index_of_summary_map localPlan569 (by decide +kernel)

private def localTags569 : Array Nat :=
  #[
  3256601254607680139049144342970379946981235082671292421, 3927893893014839858149606452553529691563877989479874599, 3735507663596036778869913111951147929807563200599359530, 4022860729677331308291871752503346022844801358821392424,
  3160818912745752047390181972923578120974351205344935979, 392995323264564129818626830616619541926596918776772886562, 3262561349317743112591372886198821887151535304968110121, 3933016456231383927679701173405984915692740679343538215,
  393570017952052576647549644145503699366473537105500504106, 394138765607981691647083646433282359412210595441313513498, 394138765607983077617195269434483369153282252373270396971, 4124581231346469320008080366172347554146955532405178966,
  394527820266931656007893288144313218654127210448076472367, 4501768496800599000376152045404177440928889939838636050, 4501768587631536235701158754778568331486842495215276040, 393180955894940511110609679541313416173593659752324665363,
  393180955894941893677897633333129791278788177781534425131, 2969248110027757063384221456527705949056933577601716247, 4501768587698438471296750624203100536036324036917133344, 394048909655168550714102948293423279828515810619206995978,
  393180955894941893677897633333129791278631097281192005647, 393953147683030286904882409946183413459664005728108613637, 4124579769844831989105162162487514837863918408573128707, 392803780321477179013137473745289531349494745808032366639,
  4501768587408528783715852523363136198491895337606713362, 394048909654900941771720579944215063552336316752151777289, 4022860717232131899340382847367440085295868219335315472, 394138765607981691647083968183777911720245296583741997099,
  4118643150060188369397556852767988513004679980517359659, 4124581231346469320008080371081870312067010063938158639, 3927078284404074068174510355481939037323126253420085295, 4501768496800599021462392521920236803102942613501313066,
  4022860717232131899340705073239295873423091232198561811, 393180955894940511110610001291796879222287438297680511019, 6002478837373111702127850453583762524444922219528235
]

private theorem localCoverage569 :
    indexedCliqueCoverage localPlan569 localIndex569 18038997932551 35113758652967 localTags569 = true := by decide +kernel

theorem localCovered569 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18038997932551 x) (upper : packedSubset x 35113758652967)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan569 localIndex569 localIndexSound569
    localCoverage569 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows569 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8

namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys570 : List Nat := [18038997932599, 18038998194743, 18039031487031, 18039031749175, 18041145416247, 18041145678391, 18041178970679, 18041179232823, 18047587867191, 18047588129335, 18047621421623, 18047621683767, 18049735350839, 18049735612983, 18049768905271, 18049769167415, 19138509560375, 19138509822519, 19138543114807, 19138543376951, 19140657044023, 19140657306167, 19140690598455, 19140690860599, 19147099494967, 19147099757111, 19147133049399, 19147133311543, 19149246978615, 19149247240759, 19149280533047, 19149280795191, 22437044443703, 22437044705847, 22437077998135, 22437078260279, 22439191927351, 22439192189495, 22439225481783, 22439225743927, 22445634378295, 22445634640439, 22445667932727, 22445668194871, 22447781861943, 22447782124087, 22447815416375, 22447815678519, 23536556071479, 23536556333623, 23536589625911, 23536589888055, 23538703555127, 23538703817271, 23538737109559, 23538737371703, 23545146006071, 23545146268215, 23545179560503, 23545179822647, 23547293489719, 23547293751863, 23547327044151, 23547327306295]

private def localRows570 : List LiftReceipt := [liftRows187[20]'(by decide), liftRows188[20]'(by decide), liftRows188[4]'(by decide), liftRows189[4]'(by decide), liftRows187[28]'(by decide), liftRows188[28]'(by decide), liftRows188[12]'(by decide), liftRows189[12]'(by decide), liftRows187[24]'(by decide), liftRows188[24]'(by decide), liftRows188[8]'(by decide), liftRows189[8]'(by decide), liftRows188[0]'(by decide), liftRows189[0]'(by decide), liftRows188[16]'(by decide), liftRows189[16]'(by decide), liftRows187[22]'(by decide), liftRows188[22]'(by decide), liftRows188[6]'(by decide), liftRows189[6]'(by decide), liftRows187[30]'(by decide), liftRows188[30]'(by decide), liftRows188[14]'(by decide), liftRows189[14]'(by decide), liftRows187[26]'(by decide), liftRows188[26]'(by decide), liftRows188[10]'(by decide), liftRows189[10]'(by decide), liftRows188[2]'(by decide), liftRows189[2]'(by decide), liftRows188[18]'(by decide), liftRows189[18]'(by decide), liftRows187[21]'(by decide), liftRows188[21]'(by decide), liftRows188[5]'(by decide), liftRows189[5]'(by decide), liftRows187[29]'(by decide), liftRows188[29]'(by decide), liftRows188[13]'(by decide), liftRows189[13]'(by decide), liftRows187[25]'(by decide), liftRows188[25]'(by decide), liftRows188[9]'(by decide), liftRows189[9]'(by decide), liftRows188[1]'(by decide), liftRows189[1]'(by decide), liftRows188[17]'(by decide), liftRows189[17]'(by decide), liftRows187[23]'(by decide), liftRows188[23]'(by decide), liftRows188[7]'(by decide), liftRows189[7]'(by decide), liftRows187[31]'(by decide), liftRows188[31]'(by decide), liftRows188[15]'(by decide), liftRows189[15]'(by decide), liftRows187[27]'(by decide), liftRows188[27]'(by decide), liftRows188[11]'(by decide), liftRows189[11]'(by decide), liftRows188[3]'(by decide), liftRows189[3]'(by decide), liftRows188[19]'(by decide), liftRows189[19]'(by decide)]

private theorem alignedRows570 :
    localRows570.map (fun row => row.record.core) = localKeys570 := by rfl

private def localPlan570 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[34]'(by decide), batch1[0]'(by decide), batch1[31]'(by decide), batch1[33]'(by decide), batch1[52]'(by decide), batch3[22]'(by decide),
  batch6[59]'(by decide), batch8[63]'(by decide), batch10[2]'(by decide), batch17[44]'(by decide), batch21[25]'(by decide), batch27[31]'(by decide),
  batch33[52]'(by decide), batch35[4]'(by decide), batch35[31]'(by decide), batch38[61]'(by decide), batch79[3]'(by decide), batch79[17]'(by decide)
]
  ears := #[]
  accepted := localKeys570.contains
  exactCore := true

private def localIndex570 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨26699799478807, 3, [0, 4, 8], 17⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17901558983223, 3, [0, 1, 4, 9], 35⟩, ⟨17901559499319, 2, [0, 3, 4, 5, 9], 26⟩,
  ⟨17901575756311, 3, [0, 3, 4, 6], 29⟩, ⟨17901626083895, 3, [0, 3, 4, 6], 25⟩, ⟨17901659640343, 3, [0, 6, 8, 9], 30⟩, ⟨17905853946391, 3, [0, 3, 7, 9], 41⟩, ⟨17918738844215, 3, [0, 3, 6, 7], 25⟩, ⟨18451314788919, 2, [0, 1, 4, 8, 9], 18⟩,
  ⟨20100582494743, 2, [0, 1, 4, 8, 9], 16⟩, ⟨20102729714199, 2, [0, 1, 4, 6, 7], 16⟩, ⟨20109172163127, 3, [4, 6, 7], 19⟩, ⟨26697651999287, 3, [0, 8, 9], 24⟩, ⟨20109172169239, 3, [4, 6, 7], 23⟩, ⟨20238021186103, 3, [0, 4, 8, 9], 25⟩
]

private theorem localIndexSound570 : checkSeedIndex localPlan570 localIndex570 = true :=
  index_of_summary_map localPlan570 (by decide +kernel)

private def localTags570 : Array Nat :=
  #[
  3256601254607680139049144342970379946981235082671226885, 3933031071381561707900067503700663988009190562512502823, 3735507663484530689151615403564956780427044560736813098, 4022860807997546403837218699938754261220514602167107624,
  3160818912634246619949347619909447264570307809043742763, 393570019322900299456800484396443527918663900561144217634, 3262554041653453283350115250263480221431568623364341801, 3933025225107403441906026260524954332433280478183161895,
  392995324816585874817930997362525387926070250089189408810, 393755641722765219432494059676494782116305910660767612954, 393755641722766604041476214993941938003882234111870304299, 4124572462336645334590571144063351256448837583924563985,
  393857344698793005646912848316674753122824726261065252911, 4501768496800599000376152045404177440928889918363602955, 4501768587542333254907036262212425569075587591541821455, 392606270067115802788725299406132050229735788126741008399,
  392606270067117183314319051672317644555671764637567615019, 2969248110027757063384220901936612886069515812350922765, 4501768587542333254907036262212350508127785506375270432, 393378453086417381183700414759848821693706171708024295439,
  392606270067117183314319051672317644554526425519763886090, 393282670653546102387725718532364039870592875935509843980, 4124590000356293305425589588281343851845056000100929545, 393474238351596181403220587566407586353858643290481426479,
  4501768587274724312524668784513921888856005168570437643, 393378453086149772241318046331412442903262340247425126403, 4022860717232131899340382847367440085295868210745774090, 393755641722765219432494381981582636320912516424125055019,
  4118643150060188369397556852764361606420597884683485227, 4124572462336645334590571148981336384425730090308141103, 3927078284404074068174510355489192536898611512567070767, 4501768496800599021498738283017330539444179813723209770,
  4022860717232131899340704835546345979018858663403786255, 392606270067115802788725621711205397323363086480851271723, 5992248169808620675803469948064025613302698358013995
]

private theorem localCoverage570 :
    indexedCliqueCoverage localPlan570 localIndex570 18038997932567 35113758652983 localTags570 = true := by decide +kernel

theorem localCovered570 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18038997932567 x) (upper : packedSubset x 35113758652983)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan570 localIndex570 localIndexSound570
    localCoverage570 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows570 kept (equal rfl ▸ correct) noClique

private def localKeys571 : List Nat := [18038997932559]

private def localRows571 : List LiftReceipt := [liftRows189[20]'(by decide)]

private theorem alignedRows571 :
    localRows571.map (fun row => row.record.core) = localKeys571 := by rfl

private def localPlan571 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[1]'(by decide), batch0[50]'(by decide), batch1[8]'(by decide), batch1[14]'(by decide), batch1[28]'(by decide), batch3[4]'(by decide),
  batch3[23]'(by decide), batch6[58]'(by decide), batch8[4]'(by decide), batch9[6]'(by decide), batch15[33]'(by decide), batch19[37]'(by decide),
  batch21[30]'(by decide), batch22[44]'(by decide), batch22[56]'(by decide), batch23[34]'(by decide), batch24[61]'(by decide), batch36[45]'(by decide)
]
  ears := #[]
  accepted := localKeys571.contains
  exactCore := true

private def localIndex571 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901558975023, 3, [1, 3, 4, 6], 32⟩, ⟨17905853942287, 3, [3, 7, 9], 24⟩, ⟨18451314788879, 3, [1, 4, 8], 24⟩, ⟨19001070602767, 3, [2, 3, 8], 21⟩, ⟨26697651997199, 3, [6, 7, 8], 15⟩, ⟨17901559241231, 3, [1, 4, 9], 28⟩,
  ⟨17901559499279, 3, [3, 5, 9], 33⟩, ⟨17901575756303, 3, [4, 6, 8], 30⟩, ⟨17901592533519, 2, [0, 1, 3, 6, 8], 24⟩, ⟨17901626092047, 2, [0, 1, 3, 4, 6], 23⟩, ⟨17903706462735, 3, [4, 6, 9], 28⟩, ⟨17910148913679, 3, [4, 6, 7], 24⟩,
  ⟨17918738848271, 3, [4, 6, 7], 26⟩, ⟨18038997930527, 3, [0, 2, 4], 35⟩, ⟨18038997938703, 3, [0, 2, 4, 6], 24⟩, ⟨18038998192655, 2, [0, 1, 2, 4], 27⟩, ⟨18039065039375, 3, [3, 4, 6], 30⟩, ⟨22299605490191, 3, [4, 8, 9], 17⟩
]

private theorem localIndexSound571 : checkSeedIndex localPlan571 localIndex571 = true :=
  index_of_summary_map localPlan571 (by decide +kernel)

private def localTags571 : Array Nat :=
  #[
  3256601254607680139049144342970379946981235082668605444, 393474219442437704502653082714319289346200467440723820583, 2394559359065967588003574950674124239510323172107948043, 1398241513651780640210513620031399711866906
]

private theorem localCoverage571 :
    indexedCliqueCoverage localPlan571 localIndex571 18038997932559 35113758652991 localTags571 = true := by decide +kernel

theorem localCovered571 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18038997932559 x) (upper : packedSubset x 35113758652991)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan571 localIndex571 localIndexSound571
    localCoverage571 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows571 kept (equal rfl ▸ correct) noClique

private def localKeys572 : List Nat := [18038997932823, 18038997932839, 18038997932855, 19138509560599, 19138509560615, 19138509560631]

private def localRows572 : List LiftReceipt := [liftRows189[23]'(by decide), liftRows189[21]'(by decide), liftRows189[25]'(by decide), liftRows189[24]'(by decide), liftRows189[22]'(by decide), liftRows189[26]'(by decide)]

private theorem alignedRows572 :
    localRows572.map (fun row => row.record.core) = localKeys572 := by rfl

private def localPlan572 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch1[52]'(by decide), batch1[56]'(by decide), batch3[22]'(by decide), batch3[25]'(by decide), batch6[55]'(by decide), batch15[20]'(by decide),
  batch15[28]'(by decide), batch17[43]'(by decide), batch21[25]'(by decide), batch22[48]'(by decide), batch23[31]'(by decide), batch24[62]'(by decide),
  batch26[8]'(by decide), batch27[4]'(by decide), batch27[31]'(by decide), batch27[37]'(by decide), batch38[61]'(by decide), batch40[10]'(by decide),
  batch64[42]'(by decide), batch65[31]'(by decide), batch66[49]'(by decide), batch67[14]'(by decide), batch70[5]'(by decide), batch71[39]'(by decide),
  batch73[44]'(by decide), batch78[31]'(by decide), batch78[38]'(by decide), batch80[54]'(by decide), batch80[62]'(by decide), batch83[11]'(by decide),
  batch87[53]'(by decide), batch94[11]'(by decide), batch94[48]'(by decide), batch94[59]'(by decide), batch94[60]'(by decide), batch96[6]'(by decide),
  batch96[8]'(by decide), batch97[36]'(by decide), batch98[1]'(by decide), batch98[61]'(by decide)
]
  ears := #[]
  accepted := localKeys572.contains
  exactCore := true

private def localIndex572 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901558983223, 3, [0, 1, 4, 9], 35⟩, ⟨17901558983447, 3, [0, 1, 4, 9], 38⟩, ⟨17901559499319, 2, [0, 3, 4, 5, 9], 26⟩, ⟨17901559499543, 3, [0, 3, 4, 5], 37⟩, ⟨17901575752471, 3, [0, 6, 8, 9], 30⟩, ⟨17903706456887, 3, [0, 3, 4, 9], 29⟩,
  ⟨17903706458903, 3, [0, 4, 7, 9], 32⟩, ⟨17905853944599, 3, [0, 3, 7, 9], 29⟩, ⟨17918738844215, 3, [0, 3, 6, 7], 25⟩, ⟨18038997930767, 3, [2, 4, 8], 33⟩, ⟨18038998188823, 2, [0, 2, 3, 5, 9], 27⟩, ⟨18039065039383, 3, [0, 3, 4, 6], 30⟩,
  ⟨18041145410343, 2, [0, 3, 4, 5, 9], 22⟩, ⟨18056177795863, 3, [0, 7, 8, 9], 23⟩, ⟨18451314788919, 2, [0, 1, 4, 8, 9], 18⟩, ⟨18451314792983, 3, [0, 4, 8], 26⟩, ⟨26697651999287, 3, [0, 8, 9], 24⟩, ⟨26835090948887, 2, [0, 2, 3, 8, 9], 14⟩,
  ⟨18038997936679, 3, [0, 3, 4, 6], 33⟩, ⟨18038998452775, 3, [0, 3, 5, 9], 49⟩, ⟨18039031481143, 3, [0, 2, 3, 9], 27⟩, ⟨18039065037351, 3, [0, 3, 4, 6], 30⟩, ⟨18043292898087, 3, [0, 3, 5, 9], 25⟩, ⟨18056177797671, 3, [0, 3, 6, 7], 21⟩,
  ⟨18313875837735, 2, [0, 1, 3, 5, 6], 19⟩, ⟨20100582230839, 3, [0, 4, 8, 9], 29⟩, ⟨20100582234903, 3, [0, 4, 8, 9], 21⟩, ⟨22299605486391, 3, [0, 3, 8, 9], 23⟩, ⟨22299605490455, 3, [0, 3, 7, 8], 17⟩, ⟨22437044437783, 3, [0, 2, 3, 9], 31⟩,
  ⟨27797163624999, 3, [0, 6, 8], 17⟩, ⟨18038998190855, 2, [0, 2, 3, 5, 9], 29⟩, ⟨18039014707751, 3, [0, 4, 6, 8], 41⟩, ⟨18039031485207, 3, [0, 3, 8, 9], 45⟩, ⟨18039031483175, 3, [0, 3, 8, 9], 36⟩, ⟨18047587861271, 3, [0, 2, 3, 9], 39⟩,
  ⟨18047587863335, 3, [0, 3, 6, 9], 21⟩, ⟨22437044439847, 3, [0, 3, 8, 9], 21⟩, ⟨26835090950951, 2, [0, 3, 4, 8, 9], 16⟩, ⟨18056177797927, 3, [0, 3, 7, 9], 27⟩
]

private theorem localIndexSound572 : checkSeedIndex localPlan572 localIndex572 = true :=
  index_of_summary_map localPlan572 (by decide +kernel)

private def localTags572 : Array Nat :=
  #[
  3065036388862362857052744223633632370145961114645823491, 3927893893618350712564308023390613484410604746126262305, 394432083231775198954862745663401906235625716709304500266, 2298771080231360411963575033427523926273945948709523468,
  4501768496800599000376152045404177440928872420400037913, 393570019413777225173512429421887459789281485153116098577, 1819864762099018821311133609131575072400992343358378019, 4118643150060188369397556847851211903877053527262560280,
  393665815000120012836604889455157723832710315413701918767, 5999555566492910337593254017629543669669569432326152
]

private theorem localCoverage572 :
    indexedCliqueCoverage localPlan572 localIndex572 18038997932807 35113758653247 localTags572 = true := by decide +kernel

theorem localCovered572 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18038997932807 x) (upper : packedSubset x 35113758653247)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan572 localIndex572 localIndexSound572
    localCoverage572 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows572 kept (equal rfl ▸ correct) noClique

private def localKeys573 : List Nat := []

private def localRows573 : List LiftReceipt := []

private theorem alignedRows573 :
    localRows573.map (fun row => row.record.core) = localKeys573 := by rfl

private def localPlan573 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  
]
  ears := #[]
  accepted := localKeys573.contains
  exactCore := true

private def localIndex573 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound573 : checkSeedIndex localPlan573 localIndex573 = true :=
  index_of_summary_map localPlan573 (by decide +kernel)

private def localTags573 : Array Nat :=
  #[
  438089613320
]

private theorem localCoverage573 :
    indexedCliqueCoverage localPlan573 localIndex573 18038997932679 35113758653375 localTags573 = true := by decide +kernel

theorem localCovered573 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18038997932679 x) (upper : packedSubset x 35113758653375)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan573 localIndex573 localIndexSound573
    localCoverage573 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows573 kept (equal rfl ▸ correct) noClique

private def localKeys574 : List Nat := [18038997932647, 18038997932663, 18038997932887, 18038997932903, 18038997932919, 19138509560423, 19138509560439, 19138509560663, 19138509560679, 19138509560695]

private def localRows574 : List LiftReceipt := [liftRows189[27]'(by decide), liftRows189[29]'(by decide), liftRows190[1]'(by decide), liftRows189[31]'(by decide), liftRows190[3]'(by decide), liftRows189[28]'(by decide), liftRows189[30]'(by decide), liftRows190[2]'(by decide), liftRows190[0]'(by decide), liftRows190[4]'(by decide)]

private theorem alignedRows574 :
    localRows574.map (fun row => row.record.core) = localKeys574 := by rfl

private def localPlan574 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[1]'(by decide), batch0[50]'(by decide), batch1[8]'(by decide), batch1[14]'(by decide), batch1[34]'(by decide), batch1[52]'(by decide),
  batch1[53]'(by decide), batch2[59]'(by decide), batch2[62]'(by decide), batch3[22]'(by decide), batch3[23]'(by decide), batch3[25]'(by decide),
  batch6[52]'(by decide), batch6[55]'(by decide), batch6[59]'(by decide), batch7[60]'(by decide), batch8[61]'(by decide), batch9[0]'(by decide),
  batch15[20]'(by decide), batch15[23]'(by decide), batch15[24]'(by decide), batch17[43]'(by decide), batch17[44]'(by decide), batch19[31]'(by decide),
  batch21[24]'(by decide), batch21[26]'(by decide), batch22[36]'(by decide), batch22[46]'(by decide), batch22[52]'(by decide), batch22[56]'(by decide),
  batch23[39]'(by decide), batch24[41]'(by decide), batch24[57]'(by decide), batch26[8]'(by decide), batch26[43]'(by decide), batch27[3]'(by decide),
  batch27[29]'(by decide), batch30[8]'(by decide), batch38[55]'(by decide), batch40[9]'(by decide), batch46[61]'(by decide), batch58[25]'(by decide),
  batch59[51]'(by decide), batch59[56]'(by decide), batch69[36]'(by decide), batch78[30]'(by decide), batch78[38]'(by decide), batch80[53]'(by decide),
  batch83[11]'(by decide), batch94[48]'(by decide)
]
  ears := #[]
  accepted := localKeys574.contains
  exactCore := true

private def localIndex574 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901558975023, 3, [1, 3, 4, 6], 32⟩, ⟨17905853942287, 3, [3, 7, 9], 24⟩, ⟨18451314788879, 3, [1, 4, 8], 24⟩, ⟨19001070602767, 3, [2, 3, 8], 21⟩, ⟨17901558975071, 2, [0, 1, 4, 5, 6], 30⟩, ⟨17901558983223, 3, [0, 1, 4, 9], 35⟩,
  ⟨17901558983255, 2, [0, 1, 2, 4, 9], 28⟩, ⟨17901559235159, 3, [0, 3, 5, 9], 44⟩, ⟨17901559237191, 3, [0, 3, 5, 9], 44⟩, ⟨17901559499319, 2, [0, 3, 4, 5, 9], 26⟩, ⟨17901559499279, 3, [3, 5, 9], 33⟩, ⟨17901559499543, 3, [0, 3, 4, 5], 37⟩,
  ⟨17901575752271, 2, [3, 4, 6, 8], 25⟩, ⟨17901575752471, 3, [0, 6, 8, 9], 30⟩, ⟨17901575756311, 3, [0, 3, 4, 6], 29⟩, ⟨17901592529487, 3, [3, 8, 9], 30⟩, ⟨17901626081879, 2, [0, 1, 3, 5, 6], 23⟩, ⟨17901626083919, 2, [1, 2, 3, 4, 9], 23⟩,
  ⟨17903706456887, 3, [0, 3, 4, 9], 29⟩, ⟨17903706458703, 2, [3, 6, 7, 9], 22⟩, ⟨17903706458711, 2, [0, 3, 7, 9], 22⟩, ⟨17905853944599, 3, [0, 3, 7, 9], 29⟩, ⟨17905853946391, 3, [0, 3, 7, 9], 41⟩, ⟨17910148909647, 2, [1, 2, 3, 4, 9], 20⟩,
  ⟨17918738842199, 3, [0, 2, 3, 9], 25⟩, ⟨17918738844239, 2, [1, 2, 3, 4, 9], 19⟩, ⟨18038997926735, 3, [1, 2, 8, 9], 35⟩, ⟨18038997930575, 3, [2, 3, 6], 17⟩, ⟨18038997934695, 2, [2, 3, 4, 8], 28⟩, ⟨18038997938703, 3, [0, 2, 4, 6], 24⟩,
  ⟨18038998450791, 3, [0, 3, 8, 9], 35⟩, ⟨18039031480935, 3, [0, 3, 8, 9], 35⟩, ⟨17764187128423, 2, [0, 2, 3, 5, 6], 23⟩, ⟨18041145410343, 2, [0, 3, 4, 5, 9], 22⟩, ⟨18047587861095, 3, [0, 3, 9], 23⟩, ⟨17781299888743, 3, [0, 1, 3, 9], 25⟩,
  ⟨18451314786903, 3, [2, 3, 8], 28⟩, ⟨18313875833447, 3, [1, 3, 8], 28⟩, ⟨26697651995223, 2, [0, 2, 3, 8, 9], 14⟩, ⟨26560213041767, 2, [0, 1, 3, 8, 9], 14⟩, ⟨17901592531543, 3, [0, 3, 8, 9], 36⟩, ⟨17905853942375, 3, [3, 7, 9], 25⟩,
  ⟨17910148907639, 3, [0, 1, 3, 9], 35⟩, ⟨17910148911703, 3, [0, 3, 6, 9], 35⟩, ⟨18041145414215, 2, [0, 3, 7, 9], 23⟩, ⟨20100582230631, 3, [1, 3, 8, 9], 29⟩, ⟨20100582234903, 3, [0, 4, 8, 9], 21⟩, ⟨22299605486183, 3, [0, 3, 8, 9], 23⟩,
  ⟨22437044437783, 3, [0, 2, 3, 9], 31⟩, ⟨18039014707751, 3, [0, 4, 6, 8], 41⟩
]

private theorem localIndexSound574 : checkSeedIndex localPlan574 localIndex574 = true :=
  index_of_summary_map localPlan574 (by decide +kernel)

private def localTags574 : Array Nat :=
  #[
  2490341791983227017628437837943083635804101224975302663, 396826607423279609201422052183984057344939427802030014495, 396251914379024349391986402400733409787865312218258673709, 1819864762097639975866762530335191878445475663093698604,
  4118643150060188369397556847851211903877053527262560280, 395773025599289379025088665414662963845546435139810492463, 478910793983891850888922611700087100423128966269898776, 3831295851486814617343983044943342565509482891107762189,
  393474238442272397010171833787303384522956228416862093353, 393761584279232630705028387405307823665878086116461514762, 1819864762097640316148803026286291306880465159223644172, 4118643150060188369397556847851211903877053527262560280,
  395868806570593497419018429024798321632897213766715244591, 1245160026431391090928626589168779066763558562306330659, 3927078284404074068174510350563953649944489787382759442, 396922386933082089924166530674455208389730258258232016938,
  392899540922300783528381221781043038158015173821521465390, 3831295851486814617343983044943342565509482891107762189, 395958604062759934666384508447679329761159400311721951273, 392995324816652783859189505734637710170485450302607396911,
  1881580561926956126213
]

private theorem localCoverage574 :
    indexedCliqueCoverage localPlan574 localIndex574 18038997932615 35113758653439 localTags574 = true := by decide +kernel

theorem localCovered574 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18038997932615 x) (upper : packedSubset x 35113758653439)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan574 localIndex574 localIndexSound574
    localCoverage574 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows574 kept (equal rfl ▸ correct) noClique

private def localKeys575 : List Nat := [18038997927439, 18038997927503, 18038997931535, 18038997935631, 18038998189583, 18038998197775, 18047587862031, 18588753741327, 20238021182991, 20238021183055, 20238021191183, 20787776996879, 22437044438543, 22437044700687, 22445634373135]

private def localRows575 : List LiftReceipt := [liftRows190[5]'(by decide), liftRows190[17]'(by decide), liftRows190[19]'(by decide), liftRows190[14]'(by decide), liftRows190[12]'(by decide), liftRows190[16]'(by decide), liftRows190[10]'(by decide), liftRows190[8]'(by decide), liftRows190[7]'(by decide), liftRows190[18]'(by decide), liftRows190[15]'(by decide), liftRows190[9]'(by decide), liftRows190[6]'(by decide), liftRows190[13]'(by decide), liftRows190[11]'(by decide)]

private theorem alignedRows575 :
    localRows575.map (fun row => row.record.core) = localKeys575 := by rfl

private def localPlan575 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[9]'(by decide), batch1[3]'(by decide), batch1[40]'(by decide), batch1[49]'(by decide), batch8[5]'(by decide), batch9[44]'(by decide),
  batch17[45]'(by decide), batch22[32]'(by decide), batch22[33]'(by decide), batch22[34]'(by decide), batch22[35]'(by decide), batch22[36]'(by decide),
  batch22[37]'(by decide), batch22[38]'(by decide), batch22[39]'(by decide), batch22[40]'(by decide), batch22[41]'(by decide), batch22[42]'(by decide),
  batch22[43]'(by decide), batch22[47]'(by decide), batch22[48]'(by decide), batch22[49]'(by decide), batch22[50]'(by decide), batch22[53]'(by decide),
  batch22[55]'(by decide), batch23[28]'(by decide), batch23[33]'(by decide), batch23[34]'(by decide), batch23[41]'(by decide), batch23[42]'(by decide),
  batch24[18]'(by decide), batch24[22]'(by decide), batch24[23]'(by decide), batch24[43]'(by decide), batch24[44]'(by decide), batch24[45]'(by decide),
  batch24[59]'(by decide), batch24[60]'(by decide), batch24[61]'(by decide), batch24[63]'(by decide), batch25[10]'(by decide), batch26[6]'(by decide),
  batch26[9]'(by decide), batch26[10]'(by decide), batch26[24]'(by decide), batch26[25]'(by decide), batch26[26]'(by decide), batch26[31]'(by decide),
  batch26[37]'(by decide), batch26[45]'(by decide), batch26[46]'(by decide), batch26[47]'(by decide), batch26[52]'(by decide), batch26[58]'(by decide),
  batch27[2]'(by decide), batch27[5]'(by decide), batch27[6]'(by decide), batch30[11]'(by decide), batch30[12]'(by decide), batch32[54]'(by decide),
  batch32[55]'(by decide), batch32[56]'(by decide), batch32[62]'(by decide), batch35[59]'(by decide), batch36[0]'(by decide), batch38[5]'(by decide),
  batch38[8]'(by decide), batch38[9]'(by decide), batch40[11]'(by decide), batch64[37]'(by decide), batch64[38]'(by decide), batch64[41]'(by decide),
  batch66[52]'(by decide), batch66[62]'(by decide), batch70[1]'(by decide), batch70[32]'(by decide), batch70[55]'(by decide), batch71[8]'(by decide),
  batch73[43]'(by decide), batch73[48]'(by decide), batch73[57]'(by decide), batch74[17]'(by decide), batch74[57]'(by decide), batch76[55]'(by decide),
  batch76[57]'(by decide), batch77[21]'(by decide), batch77[52]'(by decide), batch78[11]'(by decide), batch79[35]'(by decide), batch79[55]'(by decide),
  batch84[21]'(by decide), batch84[63]'(by decide)
]
  ears := #[]
  accepted := localKeys575.contains
  exactCore := true

private def localIndex575 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901559235215, 3, [1, 3, 5, 9], 44⟩, ⟨18038997927463, 3, [1, 3, 4], 16⟩, ⟨17901558974007, 3, [0, 3, 4, 6], 32⟩, ⟨17901558981519, 2, [0, 3, 4, 5, 6], 28⟩, ⟨17901592535567, 2, [0, 1, 3, 4, 6], 24⟩, ⟨17901626343951, 2, [0, 1, 4, 5, 6], 23⟩,
  ⟨17905853948431, 3, [0, 1, 4, 7], 22⟩, ⟨18038997926495, 3, [0, 2, 8], 33⟩, ⟨18038997926511, 3, [2, 3, 8], 33⟩, ⟨18038997926687, 3, [1, 2, 8], 33⟩, ⟨18038997926703, 2, [1, 2, 3, 8, 9], 29⟩, ⟨18038997926735, 3, [1, 2, 8, 9], 35⟩,
  ⟨18038997927455, 2, [1, 2, 4, 8, 9], 30⟩, ⟨18038997927471, 2, [1, 2, 4, 8, 9], 29⟩, ⟨18038997927511, 2, [0, 2, 3, 8], 30⟩, ⟨18038997927527, 2, [0, 1, 3, 8], 29⟩, ⟨18038997927695, 3, [2, 3, 8], 28⟩, ⟨18038997927703, 2, [0, 3, 4, 8, 9], 30⟩,
  ⟨18038997927719, 2, [0, 3, 4, 8, 9], 29⟩, ⟨18038997930639, 3, [2, 4, 9], 33⟩, ⟨18038997930767, 3, [2, 4, 8], 33⟩, ⟨18038997931543, 3, [2, 3, 4, 6], 32⟩, ⟨18038997931559, 3, [0, 3, 4, 6], 28⟩, ⟨18038997934863, 2, [2, 3, 4, 8], 28⟩,
  ⟨18038997935655, 3, [0, 3, 4, 6], 37⟩, ⟨18038998188623, 2, [0, 1, 2, 3, 5], 27⟩, ⟨18038998189607, 2, [0, 1, 2, 4], 27⟩, ⟨18038998192655, 2, [0, 1, 2, 4], 27⟩, ⟨18038998451727, 2, [1, 2, 3, 4, 5], 26⟩, ⟨17764120544807, 3, [3, 5, 9], 33⟩,
  ⟨18039014703695, 3, [1, 2, 8, 9], 40⟩, ⟨18039014704655, 2, [1, 2, 3, 4, 6], 25⟩, ⟨18039014704679, 2, [0, 1, 3, 4, 6], 25⟩, ⟨18039031481871, 3, [2, 3, 8], 19⟩, ⟨18039031481895, 2, [0, 1, 6, 8, 9], 24⟩, ⟨18039031484943, 2, [0, 2, 3, 6, 8], 24⟩,
  ⟨18039065036303, 3, [1, 2, 3, 4], 17⟩, ⟨18039065036327, 3, [0, 4, 6, 8], 25⟩, ⟨18039065039375, 3, [3, 4, 6], 30⟩, ⟨18039065043471, 2, [0, 1, 2, 3, 4], 23⟩, ⟨18039098589711, 3, [1, 2, 8, 9], 30⟩, ⟨18041145410127, 3, [2, 3, 5, 9], 24⟩,
  ⟨18041145411087, 3, [2, 6, 7], 25⟩, ⟨18041145411111, 2, [0, 1, 4, 6, 9], 22⟩, ⟨18043292894735, 3, [2, 3, 7], 21⟩, ⟨17768414987815, 3, [3, 7, 9], 24⟩, ⟨17768414990863, 3, [3, 7, 9], 24⟩, ⟨18043293155855, 2, [1, 2, 7, 8, 9], 21⟩,
  ⟨18043326448143, 3, [2, 3, 5], 24⟩, ⟨18047587862055, 3, [4, 6, 7], 28⟩, ⟨18047587865103, 3, [4, 6, 7], 32⟩, ⟨18047587869199, 2, [0, 1, 2, 3, 4], 20⟩, ⟨18047588123151, 3, [2, 4, 9], 21⟩, ⟨18047654969871, 2, [1, 2, 6, 8, 9], 20⟩,
  ⟨18056177795663, 2, [1, 2, 7, 8, 9], 19⟩, ⟨18056177796623, 2, [1, 2, 7, 8, 9], 19⟩, ⟨18056177796647, 2, [0, 4, 7, 9], 19⟩, ⟨18313875834407, 3, [0, 4, 8], 24⟩, ⟨18313875837455, 3, [2, 4, 8], 24⟩, ⟨19138509555215, 3, [2, 3, 8], 17⟩,
  ⟨18863631648295, 3, [1, 3, 8], 21⟩, ⟨18863631651343, 3, [1, 3, 8], 21⟩, ⟨19138509816335, 3, [2, 7, 8], 19⟩, ⟨20238021186063, 3, [2, 4, 6], 15⟩, ⟨20238021444111, 3, [2, 4, 8], 25⟩, ⟨22437044437583, 3, [1, 2, 7, 8], 17⟩,
  ⟨22437044441615, 3, [4, 8, 9], 19⟩, ⟨22437044445711, 2, [0, 1, 2, 3, 4], 15⟩, ⟨26835090949647, 3, [1, 2, 3, 4], 17⟩, ⟨18038997931599, 2, [1, 2, 4, 8, 9], 32⟩, ⟨18038997927591, 2, [0, 3, 4, 8, 9], 30⟩, ⟨18038997939727, 2, [1, 2, 4, 8, 9], 29⟩,
  ⟨18039031481935, 3, [1, 2, 3], 33⟩, ⟨18039031744015, 3, [2, 5, 8], 21⟩, ⟨18043292894799, 2, [1, 2, 3, 5, 9], 22⟩, ⟨18043360002575, 3, [2, 3, 6], 26⟩, ⟨18047587862095, 3, [1, 2, 3, 6], 22⟩, ⟨18047621416463, 3, [2, 3, 6], 23⟩,
  ⟨18451314787919, 2, [1, 2, 3, 5, 6], 19⟩, ⟨18451314796047, 3, [1, 2, 4], 19⟩, ⟨18588754003463, 3, [2, 4, 8], 25⟩, ⟨18451381896719, 3, [6, 7, 8], 19⟩, ⟨18459904722447, 3, [4, 6, 7], 21⟩, ⟨19138509555279, 2, [1, 2, 3, 4, 5], 18⟩,
  ⟨19138509562383, 3, [0, 2, 4, 8], 24⟩, ⟨19001137710607, 3, [1, 3, 6, 8], 33⟩, ⟨19147099488783, 3, [2, 3, 6], 21⟩, ⟨19550826415631, 3, [2, 3, 4, 8], 28⟩, ⟨20238088290895, 2, [1, 2, 3, 6, 8], 17⟩, ⟨20246611117583, 3, [2, 3, 4, 6], 22⟩,
  ⟨22849361298959, 3, [2, 7, 8], 28⟩, ⟨24636067694095, 3, [2, 3, 4, 8], 21⟩
]

private theorem localIndexSound575 : checkSeedIndex localPlan575 localIndex575 = true :=
  index_of_summary_map localPlan575 (by decide +kernel)

private def localTags575 : Array Nat :=
  #[
  1819864762097640316148803026286215821652746758924271627, 397784447918173190720043646868557551548145284312913739800, 4310151108073971951928609084061926201226486568920879160, 3160818821779622307883271846162057882137265992552943618,
  4028886488638953811035505820633744894058704463253143586, 400945231572904168104444737726310737976089949924246880299, 4022860717232131899340709113959001550444756455165460522, 396347709965790870971552992530658013872622752860675702827,
  399508495172341502379755783685443799235703314494179508255, 396156145100023253284489848133826948098769495345172451370, 3831295851486814617343983044943342565509482891376857119, 397592915206959448672687525413398007277139352584549171241,
  396347714350786396274544949856763714283824891054860996660, 3256601254607680139049144342970379946981252739549302789, 398832033201883476297209058591762621170554072657526521895, 1825865779567166276445942004946309735508439472683618371,
  4118643150060188369397556847851211903877053527262560280, 392707976057380607430092634979989706564407841545794093103, 478910794251504515301468034337150465559718157241552927, 394042983174328495014061917980839750988226749254144622605,
  766258092490362006149935655363107909523841273775263761, 2298771080231360411963249405659038485977012920322883587, 4501768496800599000376152045404177440928872420400037913, 399412747815552741170819492003926384763916070568677412932,
  399795881932038885725134085789042882777423175195882885161, 293339546652616901431565953812907628666968065992626230, 766258001078234376972490062273605330854666853966741508, 1724076483106915375890210444504256468836611132724871171,
  4022860717232131899340382847367440085295850725666455571, 397592883053901127328189853937271261346024886706740592683, 293346854273689508923627533701615927646996327870369842, 399023593682142633803726542892602510221760243985627283460,
  287354606082958307851372644707186916178701555141382165, 4405931987586821123977608358810780165229947201576566788, 6892904540624269404482407632911
]

private theorem localCoverage575 :
    indexedCliqueCoverage localPlan575 localIndex575 18038997927431 35113758654463 localTags575 = true := by decide +kernel

theorem localCovered575 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18038997927431 x) (upper : packedSubset x 35113758654463)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan575 localIndex575 localIndexSound575
    localCoverage575 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows575 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8

namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys576 : List Nat := [18038998057511, 18038998065703, 18038998319655, 18038998581799, 18038998589991, 18038998843943, 18039031611943, 18043293024807, 18047587992103, 18056177926695, 18056177934887, 18056178188839, 18056178450983, 18056178713127, 19138509685287, 19138510209575, 20238021313063, 21337532940839, 22437044568615, 22437044830759, 22445634503207, 22454224437799, 23536556196391, 26835091079719, 26835091604007, 26852270948903, 29034114335271, 30133625963047]

private def localRows576 : List LiftReceipt := [liftRows190[20]'(by decide), liftRows191[13]'(by decide), liftRows191[8]'(by decide), liftRows191[4]'(by decide), liftRows191[15]'(by decide), liftRows191[11]'(by decide), liftRows191[3]'(by decide), liftRows191[2]'(by decide), liftRows191[0]'(by decide), liftRows190[29]'(by decide), liftRows191[14]'(by decide), liftRows191[10]'(by decide), liftRows191[7]'(by decide), liftRows191[12]'(by decide), liftRows190[25]'(by decide), liftRows191[6]'(by decide), liftRows190[23]'(by decide), liftRows190[27]'(by decide), liftRows190[22]'(by decide), liftRows191[9]'(by decide), liftRows191[1]'(by decide), liftRows190[31]'(by decide), liftRows190[26]'(by decide), liftRows190[21]'(by decide), liftRows191[5]'(by decide), liftRows190[30]'(by decide), liftRows190[24]'(by decide), liftRows190[28]'(by decide)]

private theorem alignedRows576 :
    localRows576.map (fun row => row.record.core) = localKeys576 := by rfl

private def localPlan576 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch23[35]'(by decide), batch24[33]'(by decide), batch24[46]'(by decide), batch25[4]'(by decide), batch26[16]'(by decide), batch26[28]'(by decide),
  batch26[32]'(by decide), batch26[53]'(by decide), batch27[0]'(by decide), batch27[20]'(by decide), batch27[27]'(by decide), batch30[17]'(by decide),
  batch36[1]'(by decide), batch36[3]'(by decide), batch36[5]'(by decide), batch36[12]'(by decide), batch40[27]'(by decide), batch40[29]'(by decide),
  batch41[1]'(by decide), batch66[63]'(by decide), batch67[2]'(by decide), batch70[16]'(by decide), batch70[29]'(by decide), batch70[63]'(by decide),
  batch71[2]'(by decide), batch71[9]'(by decide), batch71[51]'(by decide), batch72[16]'(by decide), batch72[24]'(by decide), batch73[55]'(by decide),
  batch73[60]'(by decide), batch74[0]'(by decide), batch74[11]'(by decide), batch74[50]'(by decide), batch74[60]'(by decide), batch75[7]'(by decide),
  batch76[56]'(by decide), batch76[63]'(by decide), batch77[16]'(by decide), batch77[45]'(by decide), batch77[54]'(by decide), batch77[56]'(by decide),
  batch78[14]'(by decide), batch79[22]'(by decide), batch79[59]'(by decide), batch80[2]'(by decide), batch80[4]'(by decide), batch80[15]'(by decide),
  batch83[23]'(by decide), batch83[28]'(by decide), batch83[35]'(by decide), batch83[53]'(by decide), batch83[61]'(by decide), batch85[3]'(by decide),
  batch85[6]'(by decide), batch85[16]'(by decide), batch87[0]'(by decide), batch87[3]'(by decide), batch87[11]'(by decide), batch87[26]'(by decide),
  batch87[27]'(by decide), batch88[7]'(by decide), batch88[10]'(by decide), batch95[60]'(by decide), batch97[7]'(by decide), batch98[14]'(by decide)
]
  ears := #[]
  accepted := localKeys576.contains
  exactCore := true

private def localIndex576 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨18038998196775, 3, [0, 1, 4, 5], 22⟩, ⟨18039014834727, 3, [0, 4, 5, 8], 30⟩, ⟨17764153582119, 2, [0, 2, 3, 4, 6], 24⟩, ⟨18039065166375, 3, [0, 3, 6], 26⟩, ⟨18041145541159, 3, [0, 7, 8, 9], 27⟩, ⟨17768414994983, 3, [0, 2, 4, 7], 22⟩,
  ⟨18043293155879, 3, [0, 7, 8, 9], 35⟩, ⟨17772710478375, 3, [5, 6, 7, 9], 25⟩, ⟨18051882828327, 3, [0, 6, 7, 9], 21⟩, ⟨17781333443111, 3, [5, 7, 8, 9], 25⟩, ⟨18060472762919, 3, [0, 7, 8, 9], 19⟩, ⟨18588753871399, 3, [1, 7, 8], 16⟩,
  ⟨20238021444135, 3, [1, 4, 8], 21⟩, ⟨19963143799335, 3, [0, 5, 7], 17⟩, ⟨19963176829479, 3, [0, 1, 8, 9], 18⟩, ⟨20242316149287, 3, [1, 6, 7], 18⟩, ⟨26564508008999, 3, [0, 5, 8], 15⟩, ⟨26568802976295, 2, [0, 1, 6, 8, 9], 14⟩,
  ⟨31233137459751, 3, [0, 1, 7, 8], 17⟩, ⟨17764153967143, 3, [3, 5, 6, 7], 27⟩, ⟨17764154229287, 3, [3, 5, 6, 7], 23⟩, ⟨18043293549095, 3, [0, 3, 5], 17⟩, ⟨18043326579239, 3, [0, 5, 8, 9], 25⟩, ⟨17772710093351, 3, [0, 4, 7], 23⟩,
  ⟨17772710347303, 3, [3, 4, 7, 9], 33⟩, ⟨18047621546535, 3, [0, 3, 6, 9], 40⟩, ⟨17781300421159, 2, [0, 2, 3, 4, 5], 20⟩, ⟨18060473287207, 3, [0, 7, 8, 9], 25⟩, ⟨18064767861287, 3, [0, 6, 7, 9], 21⟩, ⟨18313875972647, 3, [0, 4, 7, 8], 30⟩,
  ⟨18313876226599, 3, [5, 7, 8], 19⟩, ⟨18313876488743, 3, [0, 5, 7, 8], 30⟩, ⟨18313909518887, 2, [0, 1, 3, 6, 7], 19⟩, ⟨18318170931751, 3, [0, 5, 9], 23⟩, ⟨18597343805959, 3, [1, 3, 7], 21⟩, ⟨18605933740583, 2, [0, 1, 7, 8, 9], 19⟩,
  ⟨19138509562407, 3, [1, 3, 4, 8], 22⟩, ⟨19138509947431, 3, [0, 5, 7, 8], 23⟩, ⟨19138543239719, 3, [0, 3, 5, 8], 24⟩, ⟨19142804652583, 3, [0, 3, 5], 19⟩, ⟨19147099619879, 3, [0, 3, 8], 19⟩, ⟨19155689423399, 3, [0, 3, 7, 8], 19⟩,
  ⟨19688265499175, 3, [1, 7, 8], 26⟩, ⟨19963143414311, 3, [0, 3, 4, 8], 15⟩, ⟨19971733340711, 2, [0, 3, 4, 7, 8], 17⟩, ⟨20255201059367, 2, [0, 1, 4, 6, 7], 17⟩, ⟨19980323275303, 3, [0, 3, 7, 8], 15⟩, ⟨20512899220007, 3, [0, 7, 8], 24⟩,
  ⟨22437044576807, 2, [0, 1, 3, 4, 7], 16⟩, ⟨22437045092903, 3, [0, 5, 7, 8], 19⟩, ⟨22437078123047, 3, [0, 3, 7, 8], 24⟩, ⟨22441339404839, 3, [0, 5, 8, 9], 31⟩, ⟨22454224568871, 3, [0, 5, 7, 8], 19⟩, ⟨24361189917223, 3, [1, 3, 7, 8], 15⟩,
  ⟨24653247562279, 2, [0, 1, 7, 8, 9], 16⟩, ⟨25735579320871, 3, [1, 7, 8], 21⟩, ⟨26835091087911, 2, [0, 1, 3, 4, 8], 15⟩, ⟨26560213434919, 3, [4, 5, 7, 8], 16⟩, ⟨26560246727207, 3, [3, 6, 7, 8], 16⟩, ⟨26577393173031, 2, [0, 1, 7, 8, 9], 15⟩,
  ⟨26577393435175, 2, [0, 1, 7, 8, 9], 15⟩, ⟨27659724800551, 3, [0, 3, 8], 15⟩, ⟨27934603100711, 2, [0, 1, 3, 5, 8], 15⟩, ⟨18043292901927, 2, [0, 3, 4, 7], 23⟩, ⟨20238021706279, 3, [0, 7, 8], 26⟩, ⟨28776416297511, 2, [0, 5, 6, 7, 8], 16⟩
]

private theorem localIndexSound576 : checkSeedIndex localPlan576 localIndex576 = true :=
  index_of_summary_map localPlan576 (by decide +kernel)

private def localTags576 : Array Nat :=
  #[
  3256601254607680139049144342970379946981235082671292421, 4118643240891125945010123567312613832338478573306773543, 4501768588568167534039444926723068701861828621300072495, 3741505667029264265930201041513263944874677618908729362,
  396724845987165414656582409683986230592495553427865665576, 393947203665373455539788853054888570765411755136711528513, 3927078284404074068174834557160424771490717593892749355, 393091140863927904544683645356786595735377814532492296234,
  4118643150060188369397556847851211903877053527529558020, 392420630219617541782606268439314004224608709118239834159, 4118643150060188369397556847851211903877053527262560280, 395294148511344507701180995187496508392569820521362817071,
  392995356970313237234102021173630395616155372303677915175, 392707978980049365469340330573720599737012257628774072353, 2969248110027757063384220585020335977769424016952135683, 4501768588478964553245322434156850675579016689626447904,
  397305538586829671425911563296295517859066450798831210514, 2490341791984614710393905385587370205812804053465632780, 397018195672917317264969373228704834885986123999088738335, 393474288134263313269490810024211573972302183076725067788,
  2394559359065967587982806793201261837364340328675348517, 397682661546234059632037323933567449399328929661363093530, 4022860717232131920582394056842744873579296725133824048, 392516411190921654051443044463408036133661482058911776811,
  4022860717232131899340382847367440085295850725666459649, 392612193625043154083286976854092902312129869991839203371, 392612193623772009203757344371987418034294716572956168194, 721823010818
]

private theorem localCoverage576 :
    indexedCliqueCoverage localPlan576 localIndex576 18038998057479 35113758777895 localTags576 = true := by decide +kernel

theorem localCovered576 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18038998057479 x) (upper : packedSubset x 35113758777895)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan576 localIndex576 localIndexSound576
    localCoverage576 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows576 kept (equal rfl ▸ correct) noClique

private def localKeys577 : List Nat := [18038998057495, 18038998057527, 18038998319639, 18043293024791, 18043293024823, 22437044568599]

private def localRows577 : List LiftReceipt := [liftRows191[16]'(by decide), liftRows191[20]'(by decide), liftRows191[19]'(by decide), liftRows191[18]'(by decide), liftRows191[21]'(by decide), liftRows191[17]'(by decide)]

private theorem alignedRows577 :
    localRows577.map (fun row => row.record.core) = localKeys577 := by rfl

private def localPlan577 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[34]'(by decide), batch0[54]'(by decide), batch1[32]'(by decide), batch9[16]'(by decide), batch9[29]'(by decide), batch17[62]'(by decide),
  batch23[23]'(by decide), batch23[48]'(by decide), batch24[32]'(by decide), batch24[50]'(by decide), batch25[3]'(by decide), batch26[15]'(by decide),
  batch26[51]'(by decide), batch27[12]'(by decide), batch29[37]'(by decide), batch30[1]'(by decide), batch30[16]'(by decide), batch30[36]'(by decide),
  batch30[48]'(by decide), batch32[30]'(by decide), batch32[48]'(by decide), batch32[61]'(by decide), batch33[41]'(by decide), batch33[55]'(by decide),
  batch35[21]'(by decide), batch35[63]'(by decide), batch40[16]'(by decide), batch42[15]'(by decide), batch65[21]'(by decide), batch65[41]'(by decide),
  batch70[13]'(by decide), batch70[15]'(by decide), batch71[42]'(by decide), batch71[49]'(by decide), batch72[11]'(by decide), batch72[15]'(by decide),
  batch72[38]'(by decide), batch77[3]'(by decide), batch82[36]'(by decide), batch83[17]'(by decide), batch83[25]'(by decide), batch83[54]'(by decide),
  batch83[60]'(by decide), batch96[21]'(by decide)
]
  ears := #[]
  accepted := localKeys577.contains
  exactCore := true

private def localIndex577 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17910149431831, 3, [5, 6, 7, 9], 25⟩, ⟨26701946962455, 3, [0, 5, 8], 15⟩, ⟨17901626212919, 3, [0, 8, 9], 26⟩, ⟨17901626737175, 3, [0, 8, 9], 30⟩, ⟨17905854333463, 3, [0, 5, 7, 9], 33⟩,
  ⟨18038998065687, 3, [0, 3, 4, 7], 28⟩, ⟨18038998581783, 3, [0, 3, 5, 7], 17⟩, ⟨18039014834711, 2, [0, 4, 5, 8, 9], 25⟩, ⟨18039031611927, 3, [0, 5, 8, 9], 31⟩, ⟨18039065166359, 2, [0, 3, 6, 7, 8], 23⟩, ⟨18041145541143, 3, [0, 5, 7], 25⟩,
  ⟨18047587992087, 3, [0, 7, 9], 21⟩, ⟨18056177926679, 3, [0, 5, 7, 9], 15⟩, ⟨18455609885207, 3, [7, 8, 9], 21⟩, ⟨18468494787095, 3, [0, 4, 5, 7], 30⟩, ⟨18588753871383, 3, [0, 3, 4, 7], 19⟩, ⟨19001070731831, 3, [0, 3, 5, 7], 27⟩,
  ⟨19001070993943, 3, [0, 5, 7], 21⟩, ⟨19005365699095, 3, [0, 3, 5, 7], 23⟩, ⟨19018250600983, 3, [0, 5, 7, 9], 25⟩, ⟨19138509685271, 3, [0, 5, 7], 17⟩, ⟨20100582359607, 3, [0, 4, 7, 8], 30⟩, ⟨20100582621719, 3, [4, 7, 8], 18⟩,
  ⟨19829999419927, 3, [0, 2, 6, 7], 18⟩, ⟨20238021313047, 3, [4, 7, 8], 18⟩, ⟨26835091079703, 3, [0, 7, 8], 19⟩, ⟨17901559374391, 2, [0, 1, 4, 5, 9], 28⟩, ⟨18038998319671, 3, [0, 4, 5, 7], 28⟩, ⟨18038998843927, 3, [3, 4, 5, 7], 29⟩,
  ⟨18043293418039, 3, [0, 3, 5, 7], 37⟩, ⟨18043293549079, 3, [0, 3, 5, 7], 43⟩, ⟨17781300019767, 3, [0, 5, 7, 9], 17⟩, ⟨18056178188823, 3, [0, 5, 7, 9], 29⟩, ⟨18060472762935, 3, [0, 7, 8, 9], 33⟩, ⟨18060472893975, 3, [0, 7, 8, 9], 29⟩,
  ⟨18451315442231, 2, [0, 1, 4, 5, 7], 19⟩, ⟨19138509685271, 3, [0, 3, 7, 8], 19⟩, ⟨22303900451383, 3, [0, 3, 5, 7], 39⟩, ⟨22437044568631, 3, [0, 5, 7, 8], 28⟩, ⟨22437044830743, 3, [0, 5, 7, 8], 32⟩, ⟨22441339404823, 3, [0, 5, 8, 9], 31⟩,
  ⟨22454224437783, 2, [0, 5, 7, 8, 9], 16⟩, ⟨17777005052455, 3, [0, 3, 7, 9], 29⟩
]

private theorem localIndexSound577 : checkSeedIndex localPlan577 localIndex577 = true :=
  index_of_summary_map localPlan577 (by decide +kernel)

private def localTags577 : Array Nat :=
  #[
  3735507572652208823695905100241729135252973076922302469, 393857371096677101532714617986846162266291635766918971432, 3256601345506905941553820371735597891195392754388041767, 395677199320810078105175625491747251725334445996603080743,
  3256601254607680139049144342970455303081181995573383180, 393761588663871339682768177572361963779030086759257473063, 3065036388862362857052744228573378754309202715791527937, 394048935962623123479793207114800234666190746978772713505,
  1724076574474470757836753595174115479578328762230575120, 4022860717232131899340382847367440085295850725666455571, 394432072910031391051863168678801286727740857427635929131, 394809232407110518022615423257660619680043811313822928913,
  2394559450165902458024392161814972920484990182629969958, 395772984676686004581059161565017564051886280327930249242, 393378479393136025635845329169885875377723077701182947367, 326662673060357125320813893455875
]

private theorem localCoverage577 :
    indexedCliqueCoverage localPlan577 localIndex577 18038998057495 35113758777911 localTags577 = true := by decide +kernel

theorem localCovered577 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18038998057495 x) (upper : packedSubset x 35113758777911)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan577 localIndex577 localIndexSound577
    localCoverage577 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows577 kept (equal rfl ▸ correct) noClique

private def localKeys578 : List Nat := [18038998057487, 22437044568591]

private def localRows578 : List LiftReceipt := [liftRows191[22]'(by decide), liftRows191[23]'(by decide)]

private theorem alignedRows578 :
    localRows578.map (fun row => row.record.core) = localKeys578 := by rfl

private def localPlan578 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch23[8]'(by decide), batch23[9]'(by decide), batch23[22]'(by decide), batch23[37]'(by decide), batch23[47]'(by decide), batch24[31]'(by decide),
  batch24[49]'(by decide), batch25[2]'(by decide), batch26[14]'(by decide), batch26[30]'(by decide), batch26[50]'(by decide), batch27[11]'(by decide),
  batch30[15]'(by decide), batch32[60]'(by decide), batch35[62]'(by decide), batch40[15]'(by decide)
]
  ears := #[]
  accepted := localKeys578.contains
  exactCore := true

private def localIndex578 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨18038998057503, 3, [2, 7, 8], 33⟩, ⟨18038998057519, 2, [0, 1, 5, 8, 9], 29⟩, ⟨18038998065679, 2, [2, 4, 5, 9], 28⟩, ⟨18038998319631, 3, [5, 7, 8], 32⟩, ⟨18038998581775, 3, [5, 7, 8], 30⟩, ⟨18039014834703, 2, [1, 4, 5, 9], 25⟩,
  ⟨18039031611919, 2, [2, 3, 5, 8, 9], 24⟩, ⟨17764187259407, 3, [9], 29⟩, ⟨18041145541135, 2, [2, 5, 7, 9], 22⟩, ⟨18043293024783, 3, [5, 8, 9], 25⟩, ⟨18047587992079, 2, [1, 2, 7, 9], 20⟩, ⟨17781300019727, 3, [2, 5, 7, 9], 21⟩,
  ⟨18588753871375, 3, [2, 7, 8], 26⟩, ⟨19138509685263, 2, [2, 3, 5, 7, 8], 17⟩, ⟨19963143406095, 3, [1, 3, 8], 19⟩, ⟨26560213172751, 3, [2, 5, 8], 17⟩
]

private theorem localIndexSound578 : checkSeedIndex localPlan578 localIndex578 = true :=
  index_of_summary_map localPlan578 (by decide +kernel)

private def localTags578 : Array Nat :=
  #[
  3256601254607680139049144342970379946981235082668605444, 393570017952028891952801044545612275774224553409895727143, 392420628758093597581318368860709885655052389134417727500, 4096
]

private theorem localCoverage578 :
    indexedCliqueCoverage localPlan578 localIndex578 18038998057487 35113758777919 localTags578 = true := by decide +kernel

theorem localCovered578 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18038998057487 x) (upper : packedSubset x 35113758777919)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan578 localIndex578 localIndexSound578
    localCoverage578 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows578 kept (equal rfl ▸ correct) noClique

private def localKeys579 : List Nat := [18038998057767, 18038998065959, 18038998582055, 18039031612199, 18043293025063, 18056177926951, 19138509685543, 20238021313319]

private def localRows579 : List LiftReceipt := [liftRows191[24]'(by decide), liftRows191[31]'(by decide), liftRows191[30]'(by decide), liftRows191[29]'(by decide), liftRows191[28]'(by decide), liftRows191[27]'(by decide), liftRows191[26]'(by decide), liftRows191[25]'(by decide)]

private theorem alignedRows579 :
    localRows579.map (fun row => row.record.core) = localKeys579 := by rfl

private def localPlan579 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch9[18]'(by decide), batch21[38]'(by decide), batch22[34]'(by decide), batch23[15]'(by decide), batch23[16]'(by decide), batch23[31]'(by decide),
  batch23[32]'(by decide), batch24[20]'(by decide), batch24[33]'(by decide), batch24[46]'(by decide), batch24[50]'(by decide), batch25[4]'(by decide),
  batch26[7]'(by decide), batch26[8]'(by decide), batch26[32]'(by decide), batch26[44]'(by decide), batch26[53]'(by decide), batch27[20]'(by decide),
  batch30[9]'(by decide), batch30[39]'(by decide), batch36[5]'(by decide), batch36[12]'(by decide), batch64[39]'(by decide), batch64[49]'(by decide),
  batch65[19]'(by decide), batch65[33]'(by decide), batch65[38]'(by decide), batch66[61]'(by decide), batch67[2]'(by decide), batch70[11]'(by decide),
  batch70[16]'(by decide), batch70[27]'(by decide), batch70[58]'(by decide), batch70[60]'(by decide), batch71[40]'(by decide), batch71[47]'(by decide),
  batch72[12]'(by decide), batch73[47]'(by decide), batch73[53]'(by decide), batch76[56]'(by decide), batch77[2]'(by decide), batch77[15]'(by decide),
  batch77[45]'(by decide), batch77[56]'(by decide), batch80[0]'(by decide), batch83[15]'(by decide), batch83[19]'(by decide), batch83[28]'(by decide),
  batch83[34]'(by decide), batch83[53]'(by decide), batch84[41]'(by decide), batch84[62]'(by decide), batch86[59]'(by decide), batch86[61]'(by decide),
  batch95[59]'(by decide), batch96[31]'(by decide), batch97[6]'(by decide), batch97[7]'(by decide), batch97[19]'(by decide), batch97[42]'(by decide)
]
  ears := #[]
  accepted := localKeys579.contains
  exactCore := true

private def localIndex579 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626213143, 3, [0, 8, 9], 26⟩, ⟨17918738973463, 3, [0, 5, 7, 9], 27⟩, ⟨18038997926687, 3, [1, 2, 8], 33⟩, ⟨18038998057743, 3, [5, 7, 8], 30⟩, ⟨18038998057751, 3, [0, 3, 7], 17⟩, ⟨18038998188823, 2, [0, 2, 3, 5, 9], 27⟩,
  ⟨18038998188839, 3, [0, 1, 3, 5], 19⟩, ⟨18039014703895, 2, [0, 2, 3, 6, 9], 25⟩, ⟨18039014834727, 3, [0, 4, 5, 8], 30⟩, ⟨17764153582119, 2, [0, 2, 3, 4, 6], 24⟩, ⟨18039031611927, 3, [0, 5, 8, 9], 31⟩, ⟨18039065166375, 3, [0, 3, 6], 26⟩,
  ⟨18041145410327, 2, [0, 3, 4, 5, 9], 22⟩, ⟨18041145410343, 2, [0, 3, 4, 5, 9], 22⟩, ⟨18043293155879, 3, [0, 7, 8, 9], 35⟩, ⟨18047587861271, 3, [0, 3, 7], 21⟩, ⟨17772710478375, 3, [5, 6, 7, 9], 25⟩, ⟨17781333443111, 3, [5, 7, 8, 9], 25⟩,
  ⟨18588753740567, 3, [1, 3, 8], 21⟩, ⟨19001070732055, 3, [0, 3, 5, 9], 33⟩, ⟨19963176829479, 3, [0, 1, 8, 9], 18⟩, ⟨20242316149287, 3, [1, 6, 7], 18⟩, ⟨18038997934871, 3, [0, 3, 4], 39⟩, ⟨17764120150839, 3, [0, 3, 5, 9], 35⟩,
  ⟨17764120290087, 2, [3, 4, 5, 6, 7], 28⟩, ⟨17764120552231, 2, [3, 4, 5, 6, 7], 27⟩, ⟨18038998582039, 3, [0, 3, 5, 9], 41⟩, ⟨17764153836327, 3, [3, 5, 6, 7], 27⟩, ⟨17764154229287, 3, [3, 5, 6, 7], 23⟩, ⟨18043293025047, 3, [0, 3, 5, 9], 43⟩,
  ⟨18043293549095, 3, [0, 3, 5], 17⟩, ⟨18043326448423, 3, [0, 5, 8, 9], 25⟩, ⟨18047587869479, 3, [0, 3, 4, 6], 22⟩, ⟨18047587992359, 3, [0, 1, 3, 9], 29⟩, ⟨17781299897127, 2, [3, 4, 5, 6, 7], 20⟩, ⟨18056178058023, 3, [0, 3, 5, 7], 23⟩,
  ⟨18060472763175, 3, [0, 3, 5, 7], 23⟩, ⟨18588753748743, 3, [1, 3, 4, 8], 22⟩, ⟨18313875964711, 2, [0, 1, 3, 4, 5], 19⟩, ⟨19138509562407, 3, [1, 3, 4, 8], 22⟩, ⟨19138510078759, 3, [0, 1, 3, 5], 27⟩, ⟨19138543108903, 3, [0, 3, 5, 8], 24⟩,
  ⟨19142804652583, 3, [0, 3, 5], 19⟩, ⟨19155689423399, 3, [0, 3, 7, 8], 19⟩, ⟨20255201051431, 3, [0, 1, 3, 7], 21⟩, ⟨22437044445991, 3, [0, 3, 4, 8], 22⟩, ⟨22437044568871, 3, [0, 1, 3, 7], 16⟩, ⟨22437045092903, 3, [0, 5, 7, 8], 19⟩,
  ⟨22437077992231, 3, [0, 3, 5, 8], 24⟩, ⟨22441339404839, 3, [0, 5, 8, 9], 31⟩, ⟨23536556065575, 3, [0, 3, 5, 8], 17⟩, ⟨24361189786407, 3, [0, 1, 7, 8], 21⟩, ⟨26835090957095, 3, [0, 1, 3, 4], 17⟩, ⟨26835091079975, 3, [0, 1, 3, 8], 22⟩,
  ⟨17768415126279, 2, [0, 3, 5, 7, 9], 23⟩, ⟨18056178451239, 3, [0, 3, 5, 7], 23⟩, ⟨19963143414567, 2, [0, 3, 4, 5, 6], 18⟩, ⟨20238021706279, 3, [0, 7, 8], 26⟩, ⟨21062655034151, 3, [1, 3, 8], 19⟩, ⟨22454224438055, 3, [0, 1, 3, 7], 19⟩
]

private theorem localIndexSound579 : checkSeedIndex localPlan579 localIndex579 = true :=
  index_of_summary_map localPlan579 (by decide +kernel)

private def localTags579 : Array Nat :=
  #[
  3065036388862362857052744223633632370145961114645823491, 4118643241516942648858859575368185294076965167982313505, 3741499821268036431844631042422843190992774644662337583, 3166806685489124169452073781945999713459422832003448872,
  395964583156812887528917746141269145699083282905068666914, 3927078284404074068174510350563953651093488187526418468, 393570042797959523601069794273711916971553803702257778730, 3927078284404074068174510350563953649944489787650478091,
  3256601345596122533736082233734478426188432007091650602, 393570020875501873019061704288972076660411856410106134567, 2394559359067357981785968241013196741235032676948905995, 393570017952431695100802786610047548752388050389093515290,
  3160818821779622307883271846162057882173030919936086027, 395868797801784382203375506670359114684673785171441811490, 1724076483108315978133224946987770287464419000215146530, 394144689074050890540132086703054017033017911946721624083,
  394527839356861550356238978514288740044344923546441551890, 17601044611076
]

private theorem localCoverage579 :
    indexedCliqueCoverage localPlan579 localIndex579 18038998057735 35113758778175 localTags579 = true := by decide +kernel

theorem localCovered579 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18038998057735 x) (upper : packedSubset x 35113758778175)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan579 localIndex579 localIndexSound579
    localCoverage579 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows579 kept (equal rfl ▸ correct) noClique

private def localKeys580 : List Nat := [18038998057623]

private def localRows580 : List LiftReceipt := [liftRows192[0]'(by decide)]

private theorem alignedRows580 :
    localRows580.map (fun row => row.record.core) = localKeys580 := by rfl

private def localPlan580 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch3[18]'(by decide), batch7[14]'(by decide), batch8[19]'(by decide), batch9[17]'(by decide), batch15[54]'(by decide), batch22[34]'(by decide),
  batch23[8]'(by decide), batch23[13]'(by decide), batch23[14]'(by decide), batch24[33]'(by decide), batch25[4]'(by decide), batch26[8]'(by decide),
  batch26[16]'(by decide), batch26[51]'(by decide), batch27[56]'(by decide), batch32[30]'(by decide), batch33[43]'(by decide), batch40[16]'(by decide),
  batch64[40]'(by decide), batch64[47]'(by decide), batch64[50]'(by decide), batch64[51]'(by decide), batch65[1]'(by decide), batch65[18]'(by decide),
  batch65[36]'(by decide), batch65[37]'(by decide), batch66[57]'(by decide), batch70[9]'(by decide), batch70[10]'(by decide), batch70[54]'(by decide),
  batch70[60]'(by decide), batch71[38]'(by decide), batch71[43]'(by decide), batch73[42]'(by decide), batch75[24]'(by decide), batch76[60]'(by decide),
  batch79[16]'(by decide), batch83[12]'(by decide), batch83[18]'(by decide), batch86[57]'(by decide), batch96[22]'(by decide), batch97[3]'(by decide)
]
  ears := #[]
  accepted := localKeys580.contains
  exactCore := true

private def localIndex580 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901559366295, 3, [3, 4, 5, 7], 29⟩, ⟨17901575881367, 3, [0, 5, 9], 26⟩, ⟨17901592658583, 3, [0, 3, 5, 9], 35⟩, ⟨17901626213015, 2, [3, 4, 5, 6, 9], 23⟩, ⟨17903706587799, 3, [3, 4, 5, 9], 29⟩, ⟨18038997926687, 3, [1, 2, 8], 33⟩,
  ⟨18038998057503, 3, [2, 7, 8], 33⟩, ⟨18038998057615, 3, [5, 7, 8], 30⟩, ⟨18038998057639, 3, [0, 3, 5], 15⟩, ⟨18039014834727, 3, [0, 4, 5, 8], 30⟩, ⟨18039065166375, 3, [0, 3, 6], 26⟩, ⟨18041145410343, 2, [0, 3, 4, 5, 9], 22⟩,
  ⟨18041145541159, 3, [0, 7, 8, 9], 27⟩, ⟨18047587992087, 3, [0, 7, 9], 21⟩, ⟨18451314918039, 2, [0, 2, 3, 4, 5], 18⟩, ⟨19005365699095, 3, [0, 3, 5, 7], 23⟩, ⟨20100582359703, 3, [3, 7, 8], 23⟩, ⟨26835091079703, 3, [0, 7, 8], 19⟩,
  ⟨18038997934759, 3, [0, 3, 4], 39⟩, ⟨18038998057655, 3, [0, 3, 5, 9], 45⟩, ⟨18038998057743, 3, [3, 5, 8], 32⟩, ⟨18038998057879, 3, [0, 3, 5, 9], 41⟩, ⟨18038998065815, 2, [0, 3, 4, 5, 9], 29⟩, ⟨18038998188711, 2, [0, 1, 3, 5, 9], 28⟩,
  ⟨18038998581911, 3, [0, 3, 5, 7], 35⟩, ⟨18038998581927, 3, [0, 1, 3, 9], 31⟩, ⟨18039031612071, 3, [0, 1, 3, 9], 35⟩, ⟨18043293024919, 3, [0, 3, 7], 17⟩, ⟨18043293024935, 3, [0, 3, 5, 9], 39⟩, ⟨18047587861159, 3, [0, 3, 7], 21⟩,
  ⟨18047587992359, 3, [0, 1, 3, 9], 29⟩, ⟨18056177795751, 3, [0, 7, 8, 9], 23⟩, ⟨18056177926807, 3, [0, 3, 5, 7], 33⟩, ⟨18588753740455, 3, [2, 3, 8], 21⟩, ⟨19001070731927, 3, [0, 3, 5, 7], 31⟩, ⟨19138509685415, 3, [0, 3, 5], 21⟩,
  ⟨20238021182119, 3, [3, 4, 8], 17⟩, ⟨22437044437671, 3, [0, 1, 3, 9], 31⟩, ⟨22437044568727, 3, [0, 5, 7, 8], 21⟩, ⟨26835090948775, 2, [0, 1, 3, 8, 9], 15⟩, ⟨18047587992087, 3, [0, 3, 9], 27⟩, ⟨20238021182119, 3, [1, 3, 6], 21⟩
]

private theorem localIndexSound580 : checkSeedIndex localPlan580 localIndex580 = true :=
  index_of_summary_map localPlan580 (by decide +kernel)

private def localTags580 : Array Nat :=
  #[
  2969248110027757063383897408405694610333386579583893512, 395485668070115343038716237810575021575676884895202869280, 1245160026208388743152859518405154091007676402536091679, 3927078284404074068174510350563953649944489787382759442,
  3256601345529212471521435582701834540448728960029360170, 392516411190921665961372616179533245109291038753235140647, 4405931987586821145235188763728406319132084628612452353, 3831295851486814617343983044943342565509482891107762189,
  395006755905975061028983059006157790182376268311116251177, 5993710004562652526077962041950241708065703456280587
]

private theorem localCoverage580 :
    indexedCliqueCoverage localPlan580 localIndex580 18038998057607 35113758778303 localTags580 = true := by decide +kernel

theorem localCovered580 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18038998057607 x) (upper : packedSubset x 35113758778303)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan580 localIndex580 localIndexSound580
    localCoverage580 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows580 kept (equal rfl ▸ correct) noClique

private def localKeys581 : List Nat := []

private def localRows581 : List LiftReceipt := []

private theorem alignedRows581 :
    localRows581.map (fun row => row.record.core) = localKeys581 := by rfl

private def localPlan581 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch22[32]'(by decide), batch22[36]'(by decide), batch23[10]'(by decide), batch23[11]'(by decide), batch23[12]'(by decide), batch64[48]'(by decide)
]
  ears := #[]
  accepted := localKeys581.contains
  exactCore := true

private def localIndex581 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨18038997926495, 3, [0, 2, 8], 33⟩, ⟨18038997926735, 3, [1, 2, 8, 9], 35⟩, ⟨18038998057551, 3, [0, 2, 3, 7], 31⟩, ⟨18038998057559, 2, [0, 2, 3, 5, 9], 30⟩, ⟨18038998057575, 3, [0, 3, 5], 31⟩, ⟨18038997926607, 3, [1, 2, 8, 9], 35⟩
]

private theorem localIndexSound581 : checkSeedIndex localPlan581 localIndex581 = true :=
  index_of_summary_map localPlan581 (by decide +kernel)

private def localTags581 : Array Nat :=
  #[
  293329316007316745286663337088893815056196670732107783, 392702049576070842262998361405584514990501909470692835332, 305211445251
]

private theorem localCoverage581 :
    indexedCliqueCoverage localPlan581 localIndex581 18038998057543 35113758778367 localTags581 = true := by decide +kernel

theorem localCovered581 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18038998057543 x) (upper : packedSubset x 35113758778367)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan581 localIndex581 localIndexSound581
    localCoverage581 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows581 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8

namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys582 : List Nat := [18038998061591, 18038998061607, 18038998061863, 18038998323751, 18043293028903, 18056177930791, 18056177931047, 19138509689383, 20238021317159, 22437044572711, 22437044834855]

private def localRows582 : List LiftReceipt := [liftRows192[9]'(by decide), liftRows192[1]'(by decide), liftRows192[10]'(by decide), liftRows192[7]'(by decide), liftRows192[6]'(by decide), liftRows192[5]'(by decide), liftRows192[11]'(by decide), liftRows192[4]'(by decide), liftRows192[3]'(by decide), liftRows192[2]'(by decide), liftRows192[8]'(by decide)]

private theorem alignedRows582 :
    localRows582.map (fun row => row.record.core) = localKeys582 := by rfl

private def localPlan582 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch3[28]'(by decide), batch8[21]'(by decide), batch9[16]'(by decide), batch19[58]'(by decide), batch22[36]'(by decide), batch22[47]'(by decide),
  batch22[48]'(by decide), batch22[57]'(by decide), batch23[11]'(by decide), batch23[12]'(by decide), batch23[21]'(by decide), batch23[32]'(by decide),
  batch23[44]'(by decide), batch23[45]'(by decide), batch24[25]'(by decide), batch24[26]'(by decide), batch24[32]'(by decide), batch24[33]'(by decide),
  batch24[46]'(by decide), batch24[62]'(by decide), batch25[4]'(by decide), batch26[8]'(by decide), batch26[15]'(by decide), batch26[16]'(by decide),
  batch26[32]'(by decide), batch26[53]'(by decide), batch27[8]'(by decide), batch27[34]'(by decide), batch27[58]'(by decide), batch30[36]'(by decide),
  batch30[41]'(by decide), batch33[41]'(by decide), batch35[63]'(by decide), batch36[1]'(by decide), batch36[12]'(by decide), batch40[16]'(by decide),
  batch41[1]'(by decide), batch64[51]'(by decide), batch64[60]'(by decide), batch64[61]'(by decide), batch64[62]'(by decide), batch64[63]'(by decide),
  batch65[3]'(by decide), batch65[24]'(by decide), batch65[34]'(by decide), batch66[59]'(by decide), batch70[2]'(by decide), batch70[5]'(by decide),
  batch70[14]'(by decide), batch70[60]'(by decide), batch70[62]'(by decide), batch71[2]'(by decide), batch71[47]'(by decide), batch71[48]'(by decide),
  batch71[50]'(by decide), batch72[13]'(by decide), batch72[24]'(by decide), batch73[44]'(by decide), batch73[54]'(by decide), batch76[63]'(by decide),
  batch77[43]'(by decide), batch77[56]'(by decide), batch80[0]'(by decide), batch80[1]'(by decide), batch83[19]'(by decide), batch83[22]'(by decide),
  batch83[53]'(by decide), batch83[58]'(by decide), batch86[61]'(by decide), batch86[63]'(by decide), batch95[60]'(by decide), batch96[21]'(by decide),
  batch96[50]'(by decide), batch97[5]'(by decide), batch97[20]'(by decide), batch97[44]'(by decide)
]
  ears := #[]
  accepted := localKeys582.contains
  exactCore := true

private def localIndex582 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901559501367, 2, [0, 3, 4, 5, 9], 26⟩, ⟨17901592662551, 3, [0, 5, 8, 9], 28⟩, ⟨17901626212919, 3, [0, 8, 9], 26⟩, ⟨17910149042711, 3, [0, 6, 7, 9], 28⟩, ⟨18038997926735, 3, [1, 2, 8, 9], 35⟩, ⟨18038997930639, 3, [2, 4, 9], 33⟩,
  ⟨18038997930767, 3, [2, 4, 8], 33⟩, ⟨18038997938711, 3, [0, 3, 4, 6], 33⟩, ⟨18038998057559, 2, [0, 2, 3, 5, 9], 30⟩, ⟨18038998057575, 3, [0, 3, 5], 31⟩, ⟨18038998061583, 2, [2, 4, 8, 9], 31⟩, ⟨18038998188839, 3, [0, 1, 3, 5], 19⟩,
  ⟨18038998454807, 3, [0, 3, 5, 9], 49⟩, ⟨17764120547879, 3, [0, 3, 4, 5], 19⟩, ⟨18039014707735, 3, [0, 6, 8], 26⟩, ⟨18039014707751, 3, [0, 6, 8], 26⟩, ⟨18039014834711, 2, [0, 4, 5, 8, 9], 25⟩, ⟨18039014834727, 3, [0, 4, 5, 8], 30⟩,
  ⟨17764153582119, 2, [0, 2, 3, 4, 6], 24⟩, ⟨18039065039383, 3, [0, 3, 4, 6], 30⟩, ⟨18039065166375, 3, [0, 3, 6], 26⟩, ⟨18041145410343, 2, [0, 3, 4, 5, 9], 22⟩, ⟨18041145541143, 3, [0, 5, 7], 25⟩, ⟨18041145541159, 3, [0, 7, 8, 9], 27⟩,
  ⟨18043293155879, 3, [0, 7, 8, 9], 35⟩, ⟨17772710478375, 3, [5, 6, 7, 9], 25⟩, ⟨18056177799703, 3, [0, 3, 6, 7], 21⟩, ⟨18451314790967, 3, [1, 4, 9], 21⟩, ⟨18451314922007, 2, [0, 1, 4, 6, 7], 18⟩, ⟨19001070731831, 3, [0, 3, 5, 7], 27⟩,
  ⟨19001070735895, 3, [0, 5, 9], 19⟩, ⟨20100582359607, 3, [0, 4, 7, 8], 30⟩, ⟨20238021313047, 3, [4, 7, 8], 18⟩, ⟨20238021444135, 3, [1, 4, 8], 21⟩, ⟨20242316149287, 3, [1, 6, 7], 18⟩, ⟨26835091079703, 3, [0, 7, 8], 19⟩,
  ⟨31233137459751, 3, [0, 1, 7, 8], 17⟩, ⟨18038998057879, 3, [0, 3, 5, 9], 41⟩, ⟨17764120154679, 3, [0, 4, 5, 9], 17⟩, ⟨18038998061719, 2, [0, 3, 4, 5, 9], 31⟩, ⟨18038998061735, 3, [0, 1, 3, 9], 43⟩, ⟨18038998061847, 3, [0, 3, 4, 9], 43⟩,
  ⟨18038998069799, 3, [0, 1, 3, 4], 22⟩, ⟨18038998323735, 3, [0, 4, 5, 7], 31⟩, ⟨17764120556071, 2, [3, 4, 5, 6, 7], 27⟩, ⟨17764153709095, 3, [0, 3, 5, 6], 28⟩, ⟨18043292897815, 3, [0, 7, 8, 9], 35⟩, ⟨18043292898087, 3, [0, 3, 5, 9], 25⟩,
  ⟨17768415515175, 3, [0, 3, 5, 9], 41⟩, ⟨18047587992359, 3, [0, 1, 3, 9], 29⟩, ⟨18047587996199, 3, [0, 3, 6, 7], 20⟩, ⟨17772710347303, 3, [3, 4, 7, 9], 33⟩, ⟨18056178058023, 3, [0, 3, 5, 7], 23⟩, ⟨18056178061863, 3, [0, 4, 5, 7], 19⟩,
  ⟨18056178324007, 3, [0, 3, 5, 7], 23⟩, ⟨17785594860071, 3, [0, 3, 7, 9], 33⟩, ⟨18064767861287, 3, [0, 6, 7, 9], 21⟩, ⟨18313875837735, 2, [0, 1, 3, 5, 6], 19⟩, ⟨18313875968551, 3, [0, 7, 8], 22⟩, ⟨19138509947431, 3, [0, 5, 7, 8], 23⟩,
  ⟨18867926618663, 3, [0, 3, 9], 23⟩, ⟨19155689423399, 3, [0, 3, 7, 8], 19⟩, ⟨20255201051431, 3, [0, 1, 3, 7], 21⟩, ⟨19980323148327, 3, [0, 3, 4, 7], 21⟩, ⟨22437044568871, 3, [0, 1, 3, 7], 16⟩, ⟨22437044572695, 3, [0, 3, 7, 8], 35⟩,
  ⟨22441339404839, 3, [0, 5, 8, 9], 31⟩, ⟨22454224310823, 3, [0, 3, 7, 8], 19⟩, ⟨26835091079975, 3, [0, 1, 3, 8], 22⟩, ⟨26835091083815, 3, [0, 1, 3, 8], 22⟩, ⟨18043292901927, 2, [0, 3, 4, 7], 23⟩, ⟨17777005052455, 3, [0, 3, 7, 9], 29⟩,
  ⟨18863631782695, 3, [0, 3, 4, 5], 21⟩, ⟨19963143410471, 3, [0, 1, 3], 21⟩, ⟨21062655037991, 3, [1, 3, 8], 19⟩, ⟨23261678293543, 3, [0, 3, 7, 8], 20⟩
]

private theorem localIndexSound582 : checkSeedIndex localPlan582 localIndex582 = true :=
  index_of_summary_map localPlan582 (by decide +kernel)

private def localTags582 : Array Nat :=
  #[
  2394559359065967566777144038602337396336323916537987078, 398927814173187594329453480893127075611019155198137270298, 4501768496800599003595702993110020645399954386651643947, 398742270694411090201457532078466925314113136055334670405,
  4022860717232131899340382852348290370462255774265315391, 396635017802950301601205165980263256885892985956061872171, 397497102081525170499369659386835122702873148164689891343, 3065036388862362857052744228584259750773024683075833881,
  395767042120153101543319359197753745828464165455969517601, 394240497904874556192295772535562892454187108601878482977, 393564069549556316305784242003530063585008911602831921197, 2298771080232755591143290846474424547970057299333615675,
  14947882231945331251661032707465265601510367353489719321, 3735507572652208823695905100241729135252973076922302469, 392612225777298657107728201340153906269284580717505347624, 2298771080231360433241609540384340721785235632882585646,
  395102538338935530534365104334360203087284376297923018777, 393282664808230875165528402193110699191419438825511456795, 3065036388862362857052744223633632370145961114645823491, 395773053276387443206739564032532244437149402874750566433,
  398263363006699394614899947758657100528658932005559865417, 2394559359066017269291456059906262155525929343712301128, 397018188456977389657820986379102794706109471001608650778, 383128269901186028636236703149961100394519079276580888,
  392803803796691124423872255703647315738824084092860891141, 478910702595439048152337042569054578501092180618641415, 392803761412452318726533178479399484197631069409579171886, 71
]

private theorem localCoverage582 :
    indexedCliqueCoverage localPlan582 localIndex582 18038998061575 35113758782463 localTags582 = true := by decide +kernel

theorem localCovered582 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18038998061575 x) (upper : packedSubset x 35113758782463)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan582 localIndex582 localIndexSound582
    localCoverage582 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows582 kept (equal rfl ▸ correct) noClique

private def localKeys583 : List Nat := [18038998059543, 18038998059559, 18038998063655, 18043293026839]

private def localRows583 : List LiftReceipt := [liftRows192[13]'(by decide), liftRows192[12]'(by decide), liftRows192[15]'(by decide), liftRows192[14]'(by decide)]

private theorem alignedRows583 :
    localRows583.map (fun row => row.record.core) = localKeys583 := by rfl

private def localPlan583 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch1[52]'(by decide), batch3[22]'(by decide), batch3[31]'(by decide), batch3[51]'(by decide), batch6[59]'(by decide), batch7[17]'(by decide),
  batch8[21]'(by decide), batch8[63]'(by decide), batch9[16]'(by decide), batch9[20]'(by decide), batch15[56]'(by decide), batch17[44]'(by decide),
  batch22[22]'(by decide), batch22[36]'(by decide), batch22[47]'(by decide), batch22[48]'(by decide), batch22[57]'(by decide), batch23[11]'(by decide),
  batch23[12]'(by decide), batch23[20]'(by decide), batch24[33]'(by decide), batch24[50]'(by decide), batch25[4]'(by decide), batch26[16]'(by decide),
  batch26[51]'(by decide), batch29[37]'(by decide), batch30[16]'(by decide), batch30[40]'(by decide), batch33[45]'(by decide), batch37[47]'(by decide),
  batch40[16]'(by decide), batch64[42]'(by decide), batch64[51]'(by decide), batch64[55]'(by decide), batch64[56]'(by decide), batch64[57]'(by decide),
  batch64[58]'(by decide), batch64[59]'(by decide), batch64[61]'(by decide), batch65[0]'(by decide), batch65[2]'(by decide), batch65[22]'(by decide),
  batch65[23]'(by decide), batch65[24]'(by decide), batch65[31]'(by decide), batch66[58]'(by decide), batch70[6]'(by decide), batch70[61]'(by decide),
  batch71[39]'(by decide), batch71[44]'(by decide), batch73[45]'(by decide), batch76[61]'(by decide), batch79[21]'(by decide), batch83[20]'(by decide),
  batch83[21]'(by decide), batch86[62]'(by decide), batch96[22]'(by decide), batch98[63]'(by decide)
]
  ears := #[]
  accepted := localKeys583.contains
  exactCore := true

private def localIndex583 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901558983223, 3, [0, 1, 4, 9], 35⟩, ⟨17901559499319, 2, [0, 3, 4, 5, 9], 26⟩, ⟨17901559503383, 2, [0, 3, 4, 5, 9], 26⟩, ⟨17901559630359, 3, [0, 3, 5, 7], 33⟩, ⟨17901575756311, 3, [0, 3, 4, 6], 29⟩, ⟨17901575883287, 2, [0, 4, 6, 8, 9], 25⟩,
  ⟨17901592662551, 3, [0, 5, 8, 9], 28⟩, ⟨17901626083895, 3, [0, 3, 4, 6], 25⟩, ⟨17901626212919, 3, [0, 8, 9], 26⟩, ⟨17901626214935, 3, [3, 4, 6, 9], 25⟩, ⟨17903706589719, 3, [0, 4, 7, 9], 36⟩, ⟨17905853946391, 3, [0, 3, 7, 9], 41⟩,
  ⟨17923033811479, 3, [0, 3, 7, 9], 33⟩, ⟨18038997926735, 3, [1, 2, 8, 9], 35⟩, ⟨18038997930639, 3, [2, 4, 9], 33⟩, ⟨18038997930767, 3, [2, 4, 8], 33⟩, ⟨18038997938711, 3, [0, 3, 4, 6], 33⟩, ⟨18038998057559, 2, [0, 2, 3, 5, 9], 30⟩,
  ⟨18038998057575, 3, [0, 3, 5], 31⟩, ⟨18038998059535, 2, [4, 5, 8, 9], 31⟩, ⟨18039014834727, 3, [0, 4, 5, 8], 30⟩, ⟨18039031611927, 3, [0, 5, 8, 9], 31⟩, ⟨18039065166375, 3, [0, 3, 6], 26⟩, ⟨18041145541159, 3, [0, 7, 8, 9], 27⟩,
  ⟨18047587992087, 3, [0, 7, 9], 21⟩, ⟨18455609885207, 3, [7, 8, 9], 21⟩, ⟨18588753871383, 3, [0, 3, 4, 7], 19⟩, ⟨19001070733847, 3, [0, 3, 8], 19⟩, ⟨20100582361623, 3, [4, 7, 8], 18⟩, ⟨22303900453399, 3, [3, 5, 9], 19⟩,
  ⟨26835091079703, 3, [0, 7, 8], 19⟩, ⟨18038997936679, 3, [0, 3, 4, 6], 33⟩, ⟨18038998057879, 3, [0, 3, 5, 9], 41⟩, ⟨18038998059575, 3, [0, 3, 4, 9], 23⟩, ⟨18038998059671, 3, [0, 3, 4, 5], 31⟩, ⟨18038998059687, 3, [0, 3, 4, 9], 43⟩,
  ⟨18038998059799, 3, [0, 3, 5, 9], 49⟩, ⟨18038998059815, 3, [0, 3, 4, 9], 33⟩, ⟨18038998061719, 2, [0, 3, 4, 5, 9], 31⟩, ⟨18038998063639, 3, [0, 3, 4, 9], 23⟩, ⟨18038998067735, 2, [0, 2, 3, 4, 9], 29⟩, ⟨18038998321687, 3, [0, 4, 5, 7], 28⟩,
  ⟨18038998321703, 3, [0, 4, 5, 7], 31⟩, ⟨18038998323735, 3, [0, 4, 5, 7], 31⟩, ⟨18038998452775, 3, [0, 3, 5, 9], 49⟩, ⟨17764153707047, 3, [0, 3, 6, 9], 32⟩, ⟨18043292895783, 3, [0, 7, 8, 9], 35⟩, ⟨18047587994151, 3, [0, 3, 6, 7], 20⟩,
  ⟨18056177797671, 3, [0, 3, 6, 7], 21⟩, ⟨18056177928727, 3, [0, 3, 7, 9], 23⟩, ⟨18588753742375, 2, [0, 2, 3, 4, 6], 19⟩, ⟨19001070733863, 3, [0, 3, 6], 19⟩, ⟨19963143408167, 2, [0, 3, 4, 8, 9], 17⟩, ⟨22437044570647, 3, [0, 3, 7, 8], 26⟩,
  ⟨22437044570663, 3, [0, 3, 8, 9], 17⟩, ⟨26835091081767, 2, [0, 3, 4, 8, 9], 15⟩, ⟨18047587992087, 3, [0, 3, 9], 27⟩, ⟨18064767861287, 3, [0, 3, 7, 9], 33⟩
]

private theorem localIndexSound583 : checkSeedIndex localPlan583 localIndex583 = true :=
  index_of_summary_map localPlan583 (by decide +kernel)

private def localTags583 : Array Nat :=
  #[
  2298771080231360412176133651123203738438082632658321420, 4501768496800599000376152045404177440928872420400037913, 394432059847973407673053697095547503241154226879840260151, 2490341791983227017628437837893593715842608581854892077,
  397401280097589581545180168486001928842249278069455978527, 4118643150060188369397556847851287315324832498551820316, 392803780411974985596213594367165291960105611843170336815, 393282702715660599522985867441872278048614091881825505283,
  395862821629106738033362777539144265558952632832130093063, 383128361490356086876621038224553166335348087467479076, 394042983174328495014061915049396529219100276901700042757, 383128269901188410488507412990672596764778241511854097,
  478910702594044549739530051120745868515704408562860037, 3735507572652208823695905100241729135252973076922302510, 3262609579585413851326084350351405009295313919608946728, 395294116358196968424722317109839740736304854144163708967,
  392899543845281766271015365174167926189120627176633073669, 3065036388862362857052744223633632371290456125614460932, 383128361490344517312812762563511317063467340625809441, 395964572835513683718858025256336420735652792313823756293,
  293357084874335749903410004290658455947116282919653390, 395671259686498501926067658770702746401862297776185212932, 438356348945
]

private theorem localCoverage583 :
    indexedCliqueCoverage localPlan583 localIndex583 18038998059527 35113758784511 localTags583 = true := by decide +kernel

theorem localCovered583 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18038998059527 x) (upper : packedSubset x 35113758784511)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan583 localIndex583 localIndexSound583
    localCoverage583 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows583 kept (equal rfl ▸ correct) noClique

private def localKeys584 : List Nat := []

private def localRows584 : List LiftReceipt := []

private theorem alignedRows584 :
    localRows584.map (fun row => row.record.core) = localKeys584 := by rfl

private def localPlan584 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch22[34]'(by decide), batch22[36]'(by decide), batch22[37]'(by decide), batch22[39]'(by decide), batch22[40]'(by decide), batch22[42]'(by decide),
  batch22[43]'(by decide), batch22[47]'(by decide), batch22[48]'(by decide), batch22[49]'(by decide), batch23[17]'(by decide), batch23[18]'(by decide),
  batch23[19]'(by decide), batch23[20]'(by decide), batch23[21]'(by decide), batch64[48]'(by decide), batch64[52]'(by decide), batch64[53]'(by decide),
  batch64[54]'(by decide)
]
  ears := #[]
  accepted := localKeys584.contains
  exactCore := true

private def localIndex584 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨18038997926687, 3, [1, 2, 8], 33⟩, ⟨18038997926735, 3, [1, 2, 8, 9], 35⟩, ⟨18038997927455, 2, [1, 2, 4, 8, 9], 30⟩, ⟨18038997927511, 2, [0, 2, 3, 8], 30⟩, ⟨18038997927527, 2, [0, 1, 3, 8], 29⟩, ⟨18038997927703, 2, [0, 3, 4, 8, 9], 30⟩,
  ⟨18038997927719, 2, [0, 3, 4, 8, 9], 29⟩, ⟨18038997930639, 3, [2, 4, 9], 33⟩, ⟨18038997930767, 3, [2, 4, 8], 33⟩, ⟨18038997931543, 3, [2, 3, 4, 6], 32⟩, ⟨18038998058511, 3, [3, 7, 8], 32⟩, ⟨18038998058519, 2, [0, 3, 4, 9], 30⟩,
  ⟨18038998058535, 3, [3, 4, 7], 32⟩, ⟨18038998059535, 2, [4, 5, 8, 9], 31⟩, ⟨18038998061583, 2, [2, 4, 8, 9], 31⟩, ⟨18038997926607, 3, [1, 2, 8, 9], 35⟩, ⟨18038998058575, 2, [1, 2, 5, 8, 9], 32⟩, ⟨18038998058639, 3, [5, 7, 8], 32⟩,
  ⟨18038998058767, 3, [5, 7, 8], 32⟩
]

private theorem localIndexSound584 : checkSeedIndex localPlan584 localIndex584 = true :=
  index_of_summary_map localPlan584 (by decide +kernel)

private def localTags584 : Array Nat :=
  #[
  389126364052467161453289320202544169772592307035176971, 383128269901190111838033504642621810923398321873752074, 389117594908838704844596359244409287477071802585186309, 293352700057208560462089776116171764036476209545089034,
  392702049576070842262998361405584514990501909470692835332, 393186891053156601552316402584875257159235313864618741763, 478910702594044571012694724736535492976210854283513870, 676473662315008284207635213694081991822290895181185070,
  383128269899824558746310217532055223522031497726066696, 383128269899792550894309531554941896553420795079950341, 393570004798313448927408005512495609135872851542977413125, 4405931987586821145271535163612156672328226531434496008,
  393570001875265572775205107858842796615510021825276219398, 29605080284113378552756070501516677742595
]

private theorem localCoverage584 :
    indexedCliqueCoverage localPlan584 localIndex584 18038998058503 35113758785535 localTags584 = true := by decide +kernel

theorem localCovered584 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18038998058503 x) (upper : packedSubset x 35113758785535)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan584 localIndex584 localIndexSound584
    localCoverage584 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows584 kept (equal rfl ▸ correct) noClique

private def localKeys585 : List Nat := []

private def localRows585 : List LiftReceipt := []

private theorem alignedRows585 :
    localRows585.map (fun row => row.record.core) = localKeys585 := by rfl

private def localPlan585 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  
]
  ears := #[]
  accepted := localKeys585.contains
  exactCore := true

private def localIndex585 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound585 : checkSeedIndex localPlan585 localIndex585 = true :=
  index_of_summary_map localPlan585 (by decide +kernel)

private def localTags585 : Array Nat :=
  #[
  45
]

private theorem localCoverage585 :
    indexedCliqueCoverage localPlan585 localIndex585 18038997991943 35113758719999 localTags585 = true := by decide +kernel

theorem localCovered585 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18038997991943 x) (upper : packedSubset x 35113758719999)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan585 localIndex585 localIndexSound585
    localCoverage585 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows585 kept (equal rfl ▸ correct) noClique

private def localKeys586 : List Nat := [18038998123023, 18038998123047, 18038998123063, 18038998123303, 18038998127143, 18038998385191, 18043293090343, 18043293090359, 18043293094439]

private def localRows586 : List LiftReceipt := [liftRows192[21]'(by decide), liftRows192[16]'(by decide), liftRows192[19]'(by decide), liftRows192[22]'(by decide), liftRows192[23]'(by decide), liftRows192[18]'(by decide), liftRows192[17]'(by decide), liftRows192[20]'(by decide), liftRows192[24]'(by decide)]

private theorem alignedRows586 :
    localRows586.map (fun row => row.record.core) = localKeys586 := by rfl

private def localPlan586 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[33]'(by decide), batch0[54]'(by decide), batch0[59]'(by decide), batch1[18]'(by decide), batch1[29]'(by decide), batch2[7]'(by decide),
  batch2[26]'(by decide), batch3[28]'(by decide), batch7[11]'(by decide), batch7[18]'(by decide), batch8[8]'(by decide), batch8[16]'(by decide),
  batch8[22]'(by decide), batch9[7]'(by decide), batch9[23]'(by decide), batch15[39]'(by decide), batch15[58]'(by decide), batch15[59]'(by decide),
  batch17[53]'(by decide), batch19[60]'(by decide), batch19[61]'(by decide), batch21[35]'(by decide), batch22[34]'(by decide), batch22[36]'(by decide),
  batch22[47]'(by decide), batch22[48]'(by decide), batch22[57]'(by decide), batch23[8]'(by decide), batch23[9]'(by decide), batch23[11]'(by decide),
  batch23[12]'(by decide), batch23[21]'(by decide), batch23[22]'(by decide), batch23[23]'(by decide), batch23[37]'(by decide), batch23[44]'(by decide),
  batch23[47]'(by decide), batch23[48]'(by decide), batch24[32]'(by decide), batch24[33]'(by decide), batch25[4]'(by decide), batch26[8]'(by decide),
  batch26[16]'(by decide), batch26[30]'(by decide), batch26[32]'(by decide), batch26[53]'(by decide), batch27[60]'(by decide), batch27[61]'(by decide),
  batch28[3]'(by decide), batch30[28]'(by decide), batch32[60]'(by decide), batch33[34]'(by decide), batch36[1]'(by decide), batch36[12]'(by decide),
  batch37[50]'(by decide), batch39[1]'(by decide), batch40[4]'(by decide), batch41[61]'(by decide), batch42[9]'(by decide), batch42[18]'(by decide),
  batch58[44]'(by decide), batch64[2]'(by decide), batch64[50]'(by decide), batch64[51]'(by decide), batch64[62]'(by decide), batch64[63]'(by decide),
  batch65[14]'(by decide), batch65[15]'(by decide), batch65[16]'(by decide), batch65[17]'(by decide), batch65[24]'(by decide), batch65[40]'(by decide),
  batch66[59]'(by decide), batch66[60]'(by decide), batch70[60]'(by decide), batch71[0]'(by decide), batch71[2]'(by decide), batch71[45]'(by decide),
  batch72[12]'(by decide), batch72[13]'(by decide), batch73[53]'(by decide), batch73[54]'(by decide), batch73[56]'(by decide), batch74[0]'(by decide),
  batch74[50]'(by decide), batch75[7]'(by decide), batch76[62]'(by decide), batch77[43]'(by decide), batch79[23]'(by decide), batch81[26]'(by decide),
  batch82[59]'(by decide), batch83[17]'(by decide), batch83[28]'(by decide), batch83[53]'(by decide), batch86[61]'(by decide), batch86[63]'(by decide),
  batch87[1]'(by decide), batch94[7]'(by decide), batch94[8]'(by decide), batch94[9]'(by decide), batch94[10]'(by decide), batch94[14]'(by decide),
  batch94[15]'(by decide), batch94[16]'(by decide), batch94[17]'(by decide), batch94[18]'(by decide), batch94[19]'(by decide), batch95[61]'(by decide),
  batch95[62]'(by decide), batch96[9]'(by decide), batch96[28]'(by decide), batch96[29]'(by decide), batch96[30]'(by decide), batch96[32]'(by decide),
  batch96[44]'(by decide), batch97[7]'(by decide), batch98[46]'(by decide), batch99[4]'(by decide), batch99[10]'(by decide)
]
  ears := #[]
  accepted := localKeys586.contains
  exactCore := true

private def localIndex586 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626147343, 3, [9], 29⟩, ⟨17910149431831, 3, [5, 6, 7, 9], 25⟩, ⟨17918738907663, 3, [1, 5, 7, 9], 21⟩, ⟨20100582294031, 3, [2, 3, 8], 19⟩, ⟨26697652060687, 3, [1, 5, 8], 17⟩, ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩,
  ⟨17901559042647, 3, [0, 2, 3, 9], 39⟩, ⟨17901559501367, 2, [0, 3, 4, 5, 9], 26⟩, ⟨17901575819799, 3, [0, 4, 8, 9], 34⟩, ⟨17901575946767, 3, [4, 5, 8], 32⟩, ⟨17901592592951, 3, [0, 3, 9], 27⟩, ⟨17901592597015, 3, [0, 3, 6, 9], 32⟩,
  ⟨17901592723983, 3, [3, 5, 9], 25⟩, ⟨17901626147383, 2, [0, 4, 5, 6, 9], 23⟩, ⟨17901626278423, 3, [4, 5, 6, 9], 35⟩, ⟨17903706522167, 3, [0, 5, 7, 9], 31⟩, ⟨17903706653199, 3, [1, 5, 7, 9], 31⟩, ⟨17903706653207, 3, [0, 5, 7, 9], 25⟩,
  ⟨17905854009879, 3, [0, 3, 7, 9], 39⟩, ⟨17910149104143, 2, [0, 1, 3, 7, 9], 20⟩, ⟨17910149104151, 3, [0, 3, 7, 9], 37⟩, ⟨17918738907703, 3, [0, 5, 7, 9], 17⟩, ⟨18038997926687, 3, [1, 2, 8], 33⟩, ⟨18038997926735, 3, [1, 2, 8, 9], 35⟩,
  ⟨18038997930639, 3, [2, 4, 9], 33⟩, ⟨18038997930767, 3, [2, 4, 8], 33⟩, ⟨18038997938711, 3, [0, 3, 4, 6], 33⟩, ⟨18038998057503, 3, [2, 7, 8], 33⟩, ⟨18038998057519, 2, [0, 1, 5, 8, 9], 29⟩, ⟨18038998057559, 2, [0, 2, 3, 5, 9], 30⟩,
  ⟨18038998057575, 3, [0, 3, 5], 31⟩, ⟨18038998061583, 2, [2, 4, 8, 9], 31⟩, ⟨18038998065679, 2, [2, 4, 5, 9], 28⟩, ⟨18038998065687, 3, [0, 3, 4, 7], 28⟩, ⟨18038998319631, 3, [5, 7, 8], 32⟩, ⟨18038998454807, 3, [0, 3, 5, 9], 49⟩,
  ⟨18038998581775, 3, [5, 7, 8], 30⟩, ⟨18038998581783, 3, [0, 3, 5, 7], 17⟩, ⟨18039014834711, 2, [0, 4, 5, 8, 9], 25⟩, ⟨18039014834727, 3, [0, 4, 5, 8], 30⟩, ⟨18039065166375, 3, [0, 3, 6], 26⟩, ⟨18041145410343, 2, [0, 3, 4, 5, 9], 22⟩,
  ⟨18041145541159, 3, [0, 7, 8, 9], 27⟩, ⟨18043293024783, 3, [5, 8, 9], 25⟩, ⟨18043293155879, 3, [0, 7, 8, 9], 35⟩, ⟨17772710478375, 3, [5, 6, 7, 9], 25⟩, ⟨18451314983439, 3, [5, 7, 8], 32⟩, ⟨18451314983447, 3, [0, 5, 8, 9], 21⟩,
  ⟨18451315376663, 3, [0, 5, 7, 8], 30⟩, ⟨19001070666295, 3, [0, 5, 7], 25⟩, ⟨19138509685263, 2, [2, 3, 5, 7, 8], 17⟩, ⟨20100582294071, 2, [0, 3, 4, 7, 8], 16⟩, ⟨20238021444135, 3, [1, 4, 8], 21⟩, ⟨20242316149287, 3, [1, 6, 7], 18⟩,
  ⟨22303900516887, 3, [0, 3, 5, 7], 33⟩, ⟨26697652060727, 3, [0, 7, 8], 17⟩, ⟨26714832388631, 2, [0, 2, 7, 8, 9], 14⟩, ⟨17901559173783, 3, [0, 3, 5, 9], 33⟩, ⟨17901559308855, 2, [0, 1, 4, 5, 9], 28⟩, ⟨17901559570999, 2, [0, 3, 4, 5, 7], 27⟩,
  ⟨17905854530103, 3, [0, 3, 5, 7], 33⟩, ⟨17923033874999, 3, [0, 5, 7, 9], 43⟩, ⟨18038998057743, 3, [3, 5, 8], 32⟩, ⟨18038998057879, 3, [0, 3, 5, 9], 41⟩, ⟨18038998061735, 3, [0, 1, 3, 9], 43⟩, ⟨18038998061847, 3, [0, 3, 4, 9], 43⟩,
  ⟨18038998123087, 3, [2, 5, 7, 8], 35⟩, ⟨18038998123287, 3, [0, 3, 5, 9], 41⟩, ⟨18038998127127, 3, [0, 3, 4, 9], 23⟩, ⟨18038998000167, 3, [0, 3, 4, 7], 28⟩, ⟨18038998323735, 3, [0, 4, 5, 7], 31⟩, ⟨18038998516263, 3, [0, 3, 5, 7], 17⟩,
  ⟨17764153709095, 3, [0, 3, 5, 6], 28⟩, ⟨18039031546407, 3, [0, 5, 8, 9], 31⟩, ⟨18047587992359, 3, [0, 1, 3, 9], 29⟩, ⟨18047587926567, 3, [0, 7, 9], 21⟩, ⟨17772710347303, 3, [3, 4, 7, 9], 33⟩, ⟨18056177861159, 3, [0, 5, 7, 9], 15⟩,
  ⟨18060472763175, 3, [0, 3, 5, 7], 23⟩, ⟨17785594860071, 3, [0, 3, 7, 9], 33⟩, ⟨18313875964711, 2, [0, 1, 3, 4, 5], 19⟩, ⟨18313875968551, 3, [0, 7, 8], 22⟩, ⟨18588753805863, 3, [0, 3, 4, 7], 19⟩, ⟨18313876488743, 3, [0, 5, 7, 8], 30⟩,
  ⟨18318170931751, 3, [0, 5, 9], 23⟩, ⟨18605933740583, 2, [0, 1, 7, 8, 9], 19⟩, ⟨19138509619751, 3, [0, 3, 7, 8], 19⟩, ⟨18867926618663, 3, [0, 3, 9], 23⟩, ⟨20238021247527, 3, [4, 7, 8], 18⟩, ⟨22299606073911, 3, [0, 3, 5, 7], 29⟩,
  ⟨22316785549847, 3, [0, 5, 7, 9], 21⟩, ⟨22437044568631, 3, [0, 5, 7, 8], 28⟩, ⟨22437045092903, 3, [0, 5, 7, 8], 19⟩, ⟨22441339404839, 3, [0, 5, 8, 9], 31⟩, ⟨26835091079975, 3, [0, 1, 3, 8], 22⟩, ⟨26835091083815, 3, [0, 1, 3, 8], 22⟩,
  ⟨26835091014183, 3, [0, 7, 8], 19⟩, ⟨18038998123175, 3, [0, 3, 5, 9], 41⟩, ⟨18038997996327, 3, [0, 3, 4, 5], 31⟩, ⟨18038998000423, 2, [0, 3, 4, 5, 9], 30⟩, ⟨18038998004263, 2, [0, 1, 3, 4, 9], 30⟩, ⟨17764120347431, 3, [3, 4, 5, 7], 29⟩,
  ⟨18038998258215, 3, [0, 4, 5, 7], 28⟩, ⟨18038998262311, 2, [0, 1, 4, 5, 9], 29⟩, ⟨18038998516519, 3, [0, 3, 5, 7], 35⟩, ⟨17764120613415, 3, [0, 3, 5, 7], 33⟩, ⟨18038998778407, 3, [3, 4, 5, 7], 29⟩, ⟨18043292959527, 3, [0, 3, 7], 17⟩,
  ⟨18043293483559, 3, [0, 3, 5, 7], 43⟩, ⟨18047587926567, 3, [0, 3, 9], 27⟩, ⟨18056177861415, 3, [0, 3, 5, 7], 33⟩, ⟨18056177865255, 3, [0, 3, 7, 9], 23⟩, ⟨18056178123303, 3, [0, 5, 7, 9], 29⟩, ⟨18060472828455, 3, [0, 7, 8, 9], 29⟩,
  ⟨18313876226599, 3, [0, 5, 7, 8], 28⟩, ⟨20238021706279, 3, [0, 7, 8], 26⟩, ⟨18038998057575, 3, [0, 3, 8, 9], 35⟩, ⟨19138509619751, 3, [0, 3, 5, 7], 31⟩, ⟨20242316149287, 3, [1, 3, 6, 7], 34⟩
]

private theorem localIndexSound586 : checkSeedIndex localPlan586 localIndex586 = true :=
  index_of_summary_map localPlan586 (by decide +kernel)

private def localTags586 : Array Nat :=
  #[
  1819864762097640316148803026286215821652746758924271627, 4118643150060188369397556847851211903877053527262560280, 399694056097591688349534891676800023299804095350669574191, 4022860717232131899340382852371260607838534640432713824,
  399316914229922080811193817464582420333434837732936319019, 399119367346719103194851725784556526487002030663626395687, 400274836480217284441666579554460526879433124816371454040, 3065036388862362857052744228610856635319010169929338925,
  400562084316664244877718129618517411641095323053904232481, 402190385660714033777622847102309873459443251539457609842, 3256601254607680139049144342970379946981235082671226885, 3741512974582066043664118621259097348911832921132236839,
  3735507572653598558233461241006390025427493926516359208, 394240553442449691225571788291816791882509697549439926312, 3735507572652208823695905100241729136411260164181397519, 4022860717232131920675856430266111842528943840915161128,
  393282673576616298702251188494466938984445327357078994987, 1819864762097626364566895772844649214741970609202139174, 4118643150060188369397556847851211903877053527262560280, 393474216519725544468299795891100083606846945936472801327,
  1724076484021246247956089752752987583777956101496246281, 4022860717232131899340382847367440085295850725666455571, 3735507572653616933808392129886461496259720356033396779, 396156143639101435669160907134442916001699113248360038440,
  287408681665841317538305302866282036294602109248540745, 383128269899792572245362693694672344428766351883304964, 394527814511889847348646707359861410591860626703982133253, 1724076484021246247956089747778181889658148297814900744,
  4022860717232131899340382847367440085295850725666455571, 3735507572653628843696426738819380056263848562088935467, 402765086196303908224270492458609730179193708991027413032, 1724076483108341840008502129501386890120643861620985898,
  399029564007743281310800994242482266927557558273083703315, 393761585741825611774931498741796950985252657258629500954, 401705460878657939305853976530924202080491630143136731149, 383128361601867639514289944414401416541945219214020673,
  395192354829977911657830675319759261328182297126824181765, 383128269901191813249876824432815696873570770551246854, 51042588692450227446784707097314831761413
]

private theorem localCoverage586 :
    indexedCliqueCoverage localPlan586 localIndex586 18038998123015 35113758850047 localTags586 = true := by decide +kernel

theorem localCovered586 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18038998123015 x) (upper : packedSubset x 35113758850047)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan586 localIndex586 localIndexSound586
    localCoverage586 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows586 kept (equal rfl ▸ correct) noClique

private def localKeys587 : List Nat := []

private def localRows587 : List LiftReceipt := []

private theorem alignedRows587 :
    localRows587.map (fun row => row.record.core) = localKeys587 := by rfl

private def localPlan587 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch2[7]'(by decide), batch2[8]'(by decide), batch2[11]'(by decide), batch2[12]'(by decide), batch2[14]'(by decide), batch2[15]'(by decide),
  batch2[26]'(by decide), batch22[36]'(by decide), batch22[37]'(by decide), batch22[40]'(by decide), batch22[42]'(by decide), batch22[43]'(by decide),
  batch22[49]'(by decide), batch23[17]'(by decide), batch23[18]'(by decide), batch23[19]'(by decide), batch23[21]'(by decide), batch64[52]'(by decide)
]
  ears := #[]
  accepted := localKeys587.contains
  exactCore := true

private def localIndex587 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559039519, 3, [1, 5, 9], 33⟩, ⟨17901559039575, 3, [0, 4, 9], 33⟩, ⟨17901559039631, 3, [3, 5, 6, 7], 43⟩, ⟨17901559039759, 3, [3, 5, 6, 7], 39⟩, ⟨17901559039767, 3, [0, 3, 5], 32⟩,
  ⟨17901559042647, 3, [0, 2, 3, 9], 39⟩, ⟨18038997926735, 3, [1, 2, 8, 9], 35⟩, ⟨18038997927455, 2, [1, 2, 4, 8, 9], 30⟩, ⟨18038997927527, 2, [0, 1, 3, 8], 29⟩, ⟨18038997927703, 2, [0, 3, 4, 8, 9], 30⟩, ⟨18038997927719, 2, [0, 3, 4, 8, 9], 29⟩,
  ⟨18038997931543, 3, [2, 3, 4, 6], 32⟩, ⟨18038998058511, 3, [3, 7, 8], 32⟩, ⟨18038998058519, 2, [0, 3, 4, 9], 30⟩, ⟨18038998058535, 3, [3, 4, 7], 32⟩, ⟨18038998061583, 2, [2, 4, 8, 9], 31⟩, ⟨18038998058575, 2, [1, 2, 5, 8, 9], 32⟩
]

private theorem localIndexSound587 : checkSeedIndex localPlan587 localIndex587 = true :=
  index_of_summary_map localPlan587 (by decide +kernel)

private def localTags587 : Array Nat :=
  #[
  389130748624281389757635800681649473439596359350747147, 772235634074145834834011381355476842872793173093060621, 766258092468058857712381742227789838848443471060205613, 393180954432591432531235670083177316700847566284044632067,
  4405931987586821123977600906335506833061179539717558272, 287354697627514285246802270899256284881037439682744335, 393282670562959082275060881075348826018773292638861066244, 766395473800373605185858698348393156828783343472939024,
  219226249137253284759419230942006611757943602020355
]

private theorem localCoverage587 :
    indexedCliqueCoverage localPlan587 localIndex587 18038998124039 35113758851071 localTags587 = true := by decide +kernel

theorem localCovered587 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18038998124039 x) (upper : packedSubset x 35113758851071)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan587 localIndex587 localIndexSound587
    localCoverage587 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows587 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8

namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys588 : List Nat := [18038997959183, 18038997959207, 18038997959223, 18038997959247, 18038997967375, 18038997967439, 18038998221327, 18038998229519, 18038998483471, 18038998491663, 18043292926479, 18056177828367, 18588753773071, 19138509586959, 19138510111247, 20238021214735, 20238021214799, 22437044470287, 22454224339471, 22986800284175, 23536556098063, 26835090981391, 26852270850575, 27951782478351, 29034114236943, 30133625864719, 31233137492495]

private def localRows588 : List LiftReceipt := [liftRows192[27]'(by decide), liftRows192[25]'(by decide), liftRows192[26]'(by decide), liftRows193[17]'(by decide), liftRows193[14]'(by decide), liftRows193[19]'(by decide), liftRows193[13]'(by decide), liftRows193[16]'(by decide), liftRows193[11]'(by decide), liftRows193[15]'(by decide), liftRows193[10]'(by decide), liftRows193[6]'(by decide), liftRows193[4]'(by decide), liftRows193[1]'(by decide), liftRows193[12]'(by decide), liftRows192[31]'(by decide), liftRows193[18]'(by decide), liftRows192[29]'(by decide), liftRows193[8]'(by decide), liftRows193[5]'(by decide), liftRows193[2]'(by decide), liftRows192[28]'(by decide), liftRows193[7]'(by decide), liftRows193[9]'(by decide), liftRows193[0]'(by decide), liftRows193[3]'(by decide), liftRows192[30]'(by decide)]

private theorem alignedRows588 :
    localRows588.map (fun row => row.record.core) = localKeys588 := by rfl

private def localPlan588 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch8[5]'(by decide), batch9[14]'(by decide), batch9[44]'(by decide), batch17[45]'(by decide), batch20[3]'(by decide), batch21[37]'(by decide),
  batch22[32]'(by decide), batch22[33]'(by decide), batch22[36]'(by decide), batch22[59]'(by decide), batch22[60]'(by decide), batch22[61]'(by decide),
  batch22[62]'(by decide), batch22[63]'(by decide), batch23[0]'(by decide), batch23[1]'(by decide), batch23[7]'(by decide), batch23[28]'(by decide),
  batch23[36]'(by decide), batch23[46]'(by decide), batch23[49]'(by decide), batch24[18]'(by decide), batch24[27]'(by decide), batch24[29]'(by decide),
  batch24[30]'(by decide), batch24[34]'(by decide), batch24[36]'(by decide), batch24[47]'(by decide), batch24[48]'(by decide), batch24[52]'(by decide),
  batch24[63]'(by decide), batch25[0]'(by decide), batch25[1]'(by decide), batch26[6]'(by decide), batch26[12]'(by decide), batch26[13]'(by decide),
  batch26[29]'(by decide), batch26[31]'(by decide), batch26[33]'(by decide), batch26[47]'(by decide), batch26[48]'(by decide), batch26[49]'(by decide),
  batch27[2]'(by decide), batch27[9]'(by decide), batch27[10]'(by decide), batch27[13]'(by decide), batch27[14]'(by decide), batch30[14]'(by decide),
  batch32[59]'(by decide), batch32[62]'(by decide), batch33[11]'(by decide), batch33[39]'(by decide), batch35[61]'(by decide), batch36[0]'(by decide),
  batch36[2]'(by decide), batch36[11]'(by decide), batch38[5]'(by decide), batch38[9]'(by decide), batch38[10]'(by decide), batch38[11]'(by decide),
  batch38[19]'(by decide), batch39[3]'(by decide), batch40[13]'(by decide), batch40[14]'(by decide), batch40[26]'(by decide), batch65[32]'(by decide),
  batch65[35]'(by decide), batch66[56]'(by decide), batch70[7]'(by decide), batch70[24]'(by decide), batch72[14]'(by decide), batch73[46]'(by decide),
  batch73[50]'(by decide), batch73[52]'(by decide), batch73[59]'(by decide), batch73[63]'(by decide), batch74[49]'(by decide), batch75[6]'(by decide),
  batch76[57]'(by decide), batch76[58]'(by decide), batch77[44]'(by decide), batch78[13]'(by decide), batch79[20]'(by decide), batch80[3]'(by decide),
  batch80[14]'(by decide), batch80[46]'(by decide), batch80[51]'(by decide), batch83[24]'(by decide), batch84[43]'(by decide), batch85[2]'(by decide),
  batch85[15]'(by decide), batch86[60]'(by decide), batch87[2]'(by decide), batch87[5]'(by decide), batch87[40]'(by decide), batch88[6]'(by decide),
  batch94[49]'(by decide), batch97[4]'(by decide), batch97[8]'(by decide), batch97[18]'(by decide), batch97[49]'(by decide), batch98[13]'(by decide),
  batch98[22]'(by decide), batch98[23]'(by decide)
]
  ears := #[]
  accepted := localKeys588.contains
  exactCore := true

private def localIndex588 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901592535567, 2, [0, 1, 3, 4, 6], 24⟩, ⟨17901626114583, 3, [9], 29⟩, ⟨17901626343951, 2, [0, 1, 4, 5, 6], 23⟩, ⟨17905853948431, 3, [0, 1, 4, 7], 22⟩, ⟨17910149431823, 3, [5, 6, 7, 9], 25⟩, ⟨17918738874903, 3, [0, 5, 7, 9], 21⟩,
  ⟨18038997926495, 3, [0, 2, 8], 33⟩, ⟨18038997926511, 3, [2, 3, 8], 33⟩, ⟨18038997926735, 3, [1, 2, 8, 9], 35⟩, ⟨18038997959199, 2, [1, 2, 5, 8, 9], 30⟩, ⟨18038997959215, 2, [1, 2, 5, 8, 9], 29⟩, ⟨18038997959255, 2, [0, 3, 5, 8, 9], 30⟩,
  ⟨18038997959271, 2, [0, 3, 5, 8, 9], 29⟩, ⟨18038997959439, 3, [1, 2, 5], 35⟩, ⟨18038997959447, 2, [0, 2, 3, 5, 9], 30⟩, ⟨18038997959463, 3, [0, 1, 3, 7], 35⟩, ⟨18038997967399, 2, [0, 4, 5, 9], 28⟩, ⟨18038998188623, 2, [0, 1, 2, 3, 5], 27⟩,
  ⟨18038998221351, 3, [0, 5, 7, 8], 28⟩, ⟨18038998483495, 2, [0, 1, 3, 5, 7], 26⟩, ⟨18038998712847, 2, [0, 1, 2, 3, 5], 26⟩, ⟨18039014703695, 3, [1, 2, 8, 9], 40⟩, ⟨18039014711823, 3, [0, 2, 4, 6], 26⟩, ⟨18039014736399, 3, [2, 5, 8], 21⟩,
  ⟨18039014736423, 2, [1, 4, 5, 9], 25⟩, ⟨18039014965775, 3, [2, 4, 8], 26⟩, ⟨18039015227919, 3, [2, 5, 8], 26⟩, ⟨18039031513615, 3, [1, 2, 3], 24⟩, ⟨18039031513639, 2, [0, 3, 5, 8, 9], 24⟩, ⟨18039032005135, 3, [0, 1, 2, 3], 30⟩,
  ⟨18039065043471, 2, [0, 1, 2, 3, 4], 23⟩, ⟨18039065068047, 2, [1, 2, 3, 6, 8], 23⟩, ⟨17764187161127, 3, [9], 29⟩, ⟨18041145410127, 3, [2, 3, 5, 9], 24⟩, ⟨18041145442831, 3, [2, 5, 7, 9], 26⟩, ⟨18041145442855, 2, [0, 5, 7, 9], 22⟩,
  ⟨18043292926503, 2, [0, 1, 3, 5, 7], 21⟩, ⟨18043293155855, 2, [1, 2, 7, 8, 9], 21⟩, ⟨18043293417999, 3, [2, 3, 5], 24⟩, ⟨18047587869199, 2, [0, 1, 2, 3, 4], 20⟩, ⟨18047587893775, 3, [2, 3, 7], 25⟩, ⟨18047587893799, 3, [0, 7, 9], 23⟩,
  ⟨18056177795663, 2, [1, 2, 7, 8, 9], 19⟩, ⟨18056177803791, 2, [1, 2, 4, 7], 19⟩, ⟨17781299921447, 3, [0, 5, 7, 9], 21⟩, ⟨18056178057743, 2, [1, 2, 7, 8, 9], 19⟩, ⟨18056178319887, 2, [1, 2, 7, 8, 9], 19⟩, ⟨18588753773095, 3, [1, 7, 8], 23⟩,
  ⟨19138509586983, 2, [0, 3, 5, 7, 8], 17⟩, ⟨19138509816335, 3, [2, 7, 8], 19⟩, ⟨19155689423375, 3, [2, 5, 7], 15⟩, ⟨20100582261271, 3, [2, 3, 8], 19⟩, ⟨19963143307815, 3, [1, 3, 8], 19⟩, ⟨20238021444111, 3, [2, 4, 8], 25⟩,
  ⟨20100582752783, 3, [1, 5, 7], 17⟩, ⟨20242316149263, 3, [2, 3, 7], 21⟩, ⟨22437044437583, 3, [1, 2, 7, 8], 17⟩, ⟨22437044445711, 2, [0, 1, 2, 3, 4], 15⟩, ⟨22437044470311, 3, [0, 5, 7, 8], 19⟩, ⟨22437044961807, 3, [1, 2, 7, 8], 17⟩,
  ⟨22441339404815, 2, [1, 2, 5, 7, 8], 15⟩, ⟨26697652027927, 3, [0, 5, 8], 17⟩, ⟨26835090956815, 2, [0, 1, 2, 3, 4], 14⟩, ⟨26560213074471, 3, [0, 5, 8], 17⟩, ⟨26701946962447, 3, [1, 5, 8], 15⟩, ⟨17901559505487, 2, [3, 4, 5, 6, 7], 27⟩,
  ⟨18038998483535, 3, [1, 2, 3, 5], 22⟩, ⟨18039031513615, 3, [1, 2, 5, 8], 34⟩, ⟨18043292926543, 3, [1, 2, 3], 33⟩, ⟨18043309703687, 2, [0, 1, 2, 5, 6], 22⟩, ⟨18060472762895, 3, [2, 3, 7], 24⟩, ⟨18588753748551, 3, [0, 2, 3, 8], 24⟩,
  ⟨18451314819663, 2, [1, 2, 3, 4, 5], 19⟩, ⟨18451314827791, 3, [1, 4, 7, 8], 30⟩, ⟨18451315081743, 3, [5, 7, 8], 19⟩, ⟨18451315343887, 3, [1, 5, 7, 8], 30⟩, ⟨18455609786895, 3, [1, 5, 9], 23⟩, ⟨18605933642255, 2, [0, 1, 2, 3, 7], 19⟩,
  ⟨19138509562383, 3, [0, 2, 4, 8], 24⟩, ⟨19138509587023, 3, [2, 3, 8], 15⟩, ⟨19142804554255, 3, [2, 5, 9], 19⟩, ⟨19688265400847, 3, [2, 5, 8], 17⟩, ⟨20100582269455, 3, [1, 3, 4, 8], 15⟩, ⟨20117762130447, 3, [1, 3, 7, 8], 15⟩,
  ⟨20650338075151, 3, [1, 7, 8], 24⟩, ⟨21337532842511, 3, [2, 3, 8], 15⟩, ⟨21217273725455, 3, [1, 5, 7], 19⟩, ⟨22437044732431, 3, [2, 5, 7, 8], 22⟩, ⟨23416296981007, 3, [1, 2, 7, 9], 17⟩, ⟨24636067725839, 3, [2, 7, 8], 16⟩,
  ⟨25735579320847, 3, [2, 5, 8], 17⟩, ⟨26835090981455, 3, [1, 2, 3, 8], 22⟩, ⟨26697652290063, 3, [4, 5, 7, 8], 16⟩, ⟨26835091505679, 2, [1, 2, 3, 5, 8], 15⟩, ⟨27247407841807, 3, [1, 2, 5, 8], 15⟩, ⟨27797163655695, 3, [1, 3, 8], 15⟩,
  ⟨18039014744583, 3, [0, 2, 4, 6], 28⟩, ⟨20100582269519, 2, [1, 3, 4, 5, 6], 18⟩, ⟨20238021706255, 2, [1, 2, 5, 7, 8], 18⟩, ⟨21200093889103, 3, [2, 3, 8], 19⟩, ⟨24636067725839, 3, [2, 3, 7, 8], 23⟩, ⟨28913855152655, 2, [1, 5, 6, 7, 8], 16⟩,
  ⟨27384846795279, 2, [0, 1, 2, 3, 8], 16⟩, ⟨32195210134031, 3, [1, 2, 8], 24⟩
]

private theorem localIndexSound588 : checkSeedIndex localPlan588 localIndex588 = true :=
  index_of_summary_map localPlan588 (by decide +kernel)

private def localTags588 : Array Nat :=
  #[
  2394559359065967566777144038602337396336323916537987078, 398353128345362886007569100757945709667162128027318419482, 394144718395161271984861020394777697574901543158555086906, 3065036388862362857052744223633632370145679639938338834,
  396922406024193935677953210943276244588419363817973219361, 389133671695842917476693373933547355164308183840002095, 3735507572652208823695905100241729135252973076922302469, 4501768496800601042106699965973068365546084342683992104,
  4118643242786689286885554855848608996928576947716948015, 402088586226224901591106713708210357795256667940412395605, 4118650457702180515966009813121184878820187342033719380, 4507765038040868780535960961715752823545410489584451631,
  4501768496800599000376152045404177442084063514847481944, 2490341883395379487719824655296009144227522595386036288, 3065036388862362857053072550106643620762224600436178975, 3933085147924785189627621872645698009298095318902112289,
  395294104666050059861795113502538267042338396413683761194, 3831295851486814617343983044943342565509482891376726045, 395868799263040721205267976835054553340655688846213251113, 3065036388862362857052744223633708058283923933774352418,
  4118643241762253908583998718371249365447564030462001185, 394432026233078932374928815400306185164615666645088473170, 4118643150060188369397556847851211903877053527262560280, 392324888709526659463702417138646941003733182816987250735,
  3927078284404074068174510350563953649944489787382763616, 395581451964489640031797088676118872229310980951544365098, 393665800294182103813262140646867271625287202526162063362, 766258092579566348135512514962281197673462919403671565,
  2298771080231360411963249405655411653177936811670110211, 4501768496800599000376152045404177440928872420400037913, 401041028620637093476942878657667086749328215401293156443, 2394559450455831882127957732174591877349642587150159928,
  1819864853532080941032682766933060323112963460277665818, 4118643150060188369397556847851211903877053527262560280, 392324888709504368927156624454477447787793476448885276719, 393091108710936487115779715027469347994197669277796995093,
  304945627144
]

private theorem localCoverage588 :
    indexedCliqueCoverage localPlan588 localIndex588 18038997959175 35113758680063 localTags588 = true := by decide +kernel

theorem localCovered588 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18038997959175 x) (upper : packedSubset x 35113758680063)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan588 localIndex588 localIndexSound588
    localCoverage588 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows588 kept (equal rfl ▸ correct) noClique

private def localKeys589 : List Nat := []

private def localRows589 : List LiftReceipt := []

private theorem alignedRows589 :
    localRows589.map (fun row => row.record.core) = localKeys589 := by rfl

private def localPlan589 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch3[28]'(by decide), batch22[32]'(by decide), batch22[36]'(by decide), batch22[44]'(by decide), batch22[45]'(by decide), batch22[47]'(by decide),
  batch22[48]'(by decide), batch22[57]'(by decide), batch22[61]'(by decide), batch22[62]'(by decide), batch23[0]'(by decide), batch23[1]'(by decide),
  batch23[4]'(by decide), batch23[5]'(by decide), batch23[6]'(by decide), batch23[7]'(by decide), batch23[34]'(by decide), batch23[36]'(by decide),
  batch23[43]'(by decide), batch23[46]'(by decide), batch24[26]'(by decide), batch24[48]'(by decide), batch41[30]'(by decide), batch64[43]'(by decide),
  batch64[44]'(by decide), batch64[46]'(by decide), batch65[20]'(by decide), batch94[12]'(by decide)
]
  ears := #[]
  accepted := localKeys589.contains
  exactCore := true

private def localIndex589 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901559501367, 2, [0, 3, 4, 5, 9], 26⟩, ⟨18038997926495, 3, [0, 2, 8], 33⟩, ⟨18038997926735, 3, [1, 2, 8, 9], 35⟩, ⟨18038997930527, 3, [0, 2, 4], 35⟩, ⟨18038997930543, 2, [0, 2, 4, 8, 9], 29⟩, ⟨18038997930639, 3, [2, 4, 9], 33⟩,
  ⟨18038997930767, 3, [2, 4, 8], 33⟩, ⟨18038997938711, 3, [0, 3, 4, 6], 33⟩, ⟨18038997959255, 2, [0, 3, 5, 8, 9], 30⟩, ⟨18038997959271, 2, [0, 3, 5, 8, 9], 29⟩, ⟨18038997959447, 2, [0, 2, 3, 5, 9], 30⟩, ⟨18038997959463, 3, [0, 1, 3, 7], 35⟩,
  ⟨18038997963279, 3, [1, 4, 8, 9], 26⟩, ⟨18038997963287, 3, [0, 3, 8, 9], 27⟩, ⟨18038997963303, 3, [0, 3, 7, 8], 24⟩, ⟨18038997967399, 2, [0, 4, 5, 9], 28⟩, ⟨18038998192655, 2, [0, 1, 2, 4], 27⟩, ⟨18038998221351, 3, [0, 5, 7, 8], 28⟩,
  ⟨17764120547855, 3, [3, 5, 9], 33⟩, ⟨18038998483495, 2, [0, 1, 3, 5, 7], 26⟩, ⟨18039014707751, 3, [0, 6, 8], 26⟩, ⟨18039031513639, 2, [0, 3, 5, 8, 9], 24⟩, ⟨17901559009943, 3, [0, 3, 5, 9], 33⟩, ⟨18038997963343, 3, [2, 3, 5, 6], 35⟩,
  ⟨18038997959335, 2, [0, 1, 3, 5, 9], 30⟩, ⟨18038997971471, 3, [0, 2, 4, 6], 35⟩, ⟨18038998225415, 3, [0, 3, 7, 8], 28⟩, ⟨18038998225431, 3, [0, 5, 7, 8], 31⟩
]

private theorem localIndexSound589 : checkSeedIndex localPlan589 localIndex589 = true :=
  index_of_summary_map localPlan589 (by decide +kernel)

private def localTags589 : Array Nat :=
  #[
  2394559359065967566777144038602337396336323916537987078, 392995349662179220243009886689472211763437473930923020302, 1819864762097626364566891732169674753441763431489339405, 393282670562959082275060881075333109798653693935867793420,
  478910702595437346813195782318662562392545873545924614, 393091105697347571505960251284623864687562741061507547182, 287354697315303171892255111323759647057684457980362756, 5630157419005600696868056399876
]

private theorem localCoverage589 :
    indexedCliqueCoverage localPlan589 localIndex589 18038997963271 35113758684159 localTags589 = true := by decide +kernel

theorem localCovered589 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18038997963271 x) (upper : packedSubset x 35113758684159)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan589 localIndex589 localIndexSound589
    localCoverage589 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows589 kept (equal rfl ▸ correct) noClique

private def localKeys590 : List Nat := []

private def localRows590 : List LiftReceipt := []

private theorem alignedRows590 :
    localRows590.map (fun row => row.record.core) = localKeys590 := by rfl

private def localPlan590 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[1]'(by decide), batch1[52]'(by decide), batch3[22]'(by decide), batch3[23]'(by decide), batch6[58]'(by decide), batch6[59]'(by decide),
  batch22[36]'(by decide), batch22[44]'(by decide), batch22[48]'(by decide), batch22[61]'(by decide), batch22[62]'(by decide), batch23[0]'(by decide),
  batch23[1]'(by decide), batch23[4]'(by decide), batch23[5]'(by decide), batch23[7]'(by decide), batch23[34]'(by decide), batch23[46]'(by decide),
  batch64[45]'(by decide), batch64[46]'(by decide), batch94[6]'(by decide), batch94[12]'(by decide), batch94[13]'(by decide)
]
  ears := #[]
  accepted := localKeys590.contains
  exactCore := true

private def localIndex590 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901558975023, 3, [1, 3, 4, 6], 32⟩, ⟨17901558983223, 3, [0, 1, 4, 9], 35⟩, ⟨17901559499319, 2, [0, 3, 4, 5, 9], 26⟩, ⟨17901559499279, 3, [3, 5, 9], 33⟩, ⟨17901575756303, 3, [4, 6, 8], 30⟩, ⟨17901575756311, 3, [0, 3, 4, 6], 29⟩,
  ⟨18038997926735, 3, [1, 2, 8, 9], 35⟩, ⟨18038997930527, 3, [0, 2, 4], 35⟩, ⟨18038997930767, 3, [2, 4, 8], 33⟩, ⟨18038997959255, 2, [0, 3, 5, 8, 9], 30⟩, ⟨18038997959271, 2, [0, 3, 5, 8, 9], 29⟩, ⟨18038997959447, 2, [0, 2, 3, 5, 9], 30⟩,
  ⟨18038997959463, 3, [0, 1, 3, 7], 35⟩, ⟨18038997963279, 3, [1, 4, 8, 9], 26⟩, ⟨18038997963287, 3, [0, 3, 8, 9], 27⟩, ⟨18038997967399, 2, [0, 4, 5, 9], 28⟩, ⟨18038998192655, 2, [0, 1, 2, 4], 27⟩, ⟨18038998483495, 2, [0, 1, 3, 5, 7], 26⟩,
  ⟨18038997961255, 3, [0, 3, 8, 9], 27⟩, ⟨18038997971471, 3, [0, 2, 4, 6], 35⟩, ⟨18038997965391, 3, [2, 4, 5, 6], 35⟩, ⟨18038998225431, 3, [0, 5, 7, 8], 31⟩, ⟨18038998223399, 3, [0, 5, 7, 8], 31⟩
]

private theorem localIndexSound590 : checkSeedIndex localPlan590 localIndex590 = true :=
  index_of_summary_map localPlan590 (by decide +kernel)

private def localTags590 : Array Nat :=
  #[
  1819864762097640316148803026286215821652746758926434316, 392803770090452792369190808367827890930173436664784949266, 392612193623926728790281455783412163351599024136871284738, 772245864743108865322907945261975107983878875713310736,
  293358546197564396959147855335497719052089592658657325, 34709035079933141730058707899027820969988
]

private theorem localCoverage590 :
    indexedCliqueCoverage localPlan590 localIndex590 18038997961223 35113758686207 localTags590 = true := by decide +kernel

theorem localCovered590 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18038997961223 x) (upper : packedSubset x 35113758686207)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan590 localIndex590 localIndexSound590
    localCoverage590 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows590 kept (equal rfl ▸ correct) noClique

private def localKeys591 : List Nat := [18038997960207, 18038997960271, 18038997968399, 18038998222351]

private def localRows591 : List LiftReceipt := [liftRows193[20]'(by decide), liftRows193[23]'(by decide), liftRows193[22]'(by decide), liftRows193[21]'(by decide)]

private theorem alignedRows591 :
    localRows591.map (fun row => row.record.core) = localKeys591 := by rfl

private def localPlan591 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch8[5]'(by decide), batch9[44]'(by decide), batch22[32]'(by decide), batch22[33]'(by decide), batch22[36]'(by decide), batch22[37]'(by decide),
  batch22[38]'(by decide), batch22[39]'(by decide), batch22[40]'(by decide), batch22[42]'(by decide), batch22[43]'(by decide), batch22[47]'(by decide),
  batch22[48]'(by decide), batch22[49]'(by decide), batch22[63]'(by decide), batch23[2]'(by decide), batch23[3]'(by decide), batch23[4]'(by decide),
  batch23[28]'(by decide), batch23[34]'(by decide), batch23[41]'(by decide), batch24[18]'(by decide), batch24[22]'(by decide), batch24[63]'(by decide),
  batch25[0]'(by decide), batch26[6]'(by decide), batch26[9]'(by decide), batch26[31]'(by decide), batch26[47]'(by decide), batch26[48]'(by decide),
  batch27[2]'(by decide), batch27[5]'(by decide), batch32[62]'(by decide), batch36[0]'(by decide), batch38[5]'(by decide), batch38[9]'(by decide),
  batch40[11]'(by decide), batch64[37]'(by decide), batch64[41]'(by decide), batch66[52]'(by decide), batch66[56]'(by decide), batch70[1]'(by decide),
  batch70[8]'(by decide), batch73[43]'(by decide), batch73[51]'(by decide), batch76[55]'(by decide), batch76[57]'(by decide), batch76[59]'(by decide),
  batch79[19]'(by decide), batch83[16]'(by decide)
]
  ears := #[]
  accepted := localKeys591.contains
  exactCore := true

private def localIndex591 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901592535567, 2, [0, 1, 3, 4, 6], 24⟩, ⟨17901626343951, 2, [0, 1, 4, 5, 6], 23⟩, ⟨18038997926495, 3, [0, 2, 8], 33⟩, ⟨18038997926511, 3, [2, 3, 8], 33⟩, ⟨18038997926735, 3, [1, 2, 8, 9], 35⟩, ⟨18038997927455, 2, [1, 2, 4, 8, 9], 30⟩,
  ⟨18038997927471, 2, [1, 2, 4, 8, 9], 29⟩, ⟨18038997927511, 2, [0, 2, 3, 8], 30⟩, ⟨18038997927527, 2, [0, 1, 3, 8], 29⟩, ⟨18038997927703, 2, [0, 3, 4, 8, 9], 30⟩, ⟨18038997927719, 2, [0, 3, 4, 8, 9], 29⟩, ⟨18038997930639, 3, [2, 4, 9], 33⟩,
  ⟨18038997930767, 3, [2, 4, 8], 33⟩, ⟨18038997931543, 3, [2, 3, 4, 6], 32⟩, ⟨18038997959439, 3, [1, 2, 5], 35⟩, ⟨18038997960215, 2, [2, 4, 8, 9], 30⟩, ⟨18038997960231, 2, [1, 4, 8, 9], 29⟩, ⟨18038997963279, 3, [1, 4, 8, 9], 26⟩,
  ⟨18038998188623, 2, [0, 1, 2, 3, 5], 27⟩, ⟨18038998192655, 2, [0, 1, 2, 4], 27⟩, ⟨18038998451727, 2, [1, 2, 3, 4, 5], 26⟩, ⟨18039014703695, 3, [1, 2, 8, 9], 40⟩, ⟨18039014704655, 2, [1, 2, 3, 4, 6], 25⟩, ⟨18039065043471, 2, [0, 1, 2, 3, 4], 23⟩,
  ⟨18039065068047, 2, [1, 2, 3, 6, 8], 23⟩, ⟨18041145410127, 3, [2, 3, 5, 9], 24⟩, ⟨18041145411087, 3, [2, 6, 7], 25⟩, ⟨18043293155855, 2, [1, 2, 7, 8, 9], 21⟩, ⟨18047587869199, 2, [0, 1, 2, 3, 4], 20⟩, ⟨18047587893775, 3, [2, 3, 7], 25⟩,
  ⟨18056177795663, 2, [1, 2, 7, 8, 9], 19⟩, ⟨18056177796623, 2, [1, 2, 7, 8, 9], 19⟩, ⟨19138509816335, 3, [2, 7, 8], 19⟩, ⟨20238021444111, 3, [2, 4, 8], 25⟩, ⟨22437044437583, 3, [1, 2, 7, 8], 17⟩, ⟨22437044445711, 2, [0, 1, 2, 3, 4], 15⟩,
  ⟨26835090949647, 3, [1, 2, 3, 4], 17⟩, ⟨18038997931599, 2, [1, 2, 4, 8, 9], 32⟩, ⟨18038997939727, 2, [1, 2, 4, 8, 9], 29⟩, ⟨18039031481935, 3, [1, 2, 3], 33⟩, ⟨18039031513615, 3, [1, 2, 5, 8], 34⟩, ⟨18043292894799, 2, [1, 2, 3, 5, 9], 22⟩,
  ⟨18043292927503, 3, [2, 3, 9], 26⟩, ⟨18451314787919, 2, [1, 2, 3, 5, 6], 19⟩, ⟨18451314820623, 3, [1, 7, 8], 22⟩, ⟨19138509555279, 2, [1, 2, 3, 4, 5], 18⟩, ⟨19138509562383, 3, [0, 2, 4, 8], 24⟩, ⟨19138509587983, 3, [2, 3, 8], 21⟩,
  ⟨20238021215759, 3, [2, 3, 4, 8], 23⟩, ⟨22437044471311, 3, [2, 3, 7, 8], 21⟩
]

private theorem localIndexSound591 : checkSeedIndex localPlan591 localIndex591 = true :=
  index_of_summary_map localPlan591 (by decide +kernel)

private def localTags591 : Array Nat :=
  #[
  389132210148219465859084627508017907995264376789270539, 3735507572652208823695905100241729135252973076922302469, 395102538339070730865134909386002938583457531268610719784, 3065036388862362857052744228587886103962384379108003882,
  395389884176097859649496387618063538462887249841244733473, 2298771080232756611870970366080167856786959198098231340, 4501768496800599000376152045404177440928872420400037913, 394432026232922824436482664376766290405515283562672361508,
  772254633708330679778622079210973042386922300316913684, 383128269899792572203820124692718306812646247826128941, 2490341791983227017628437837893517659906940898303148037, 395581450411821162511297140613369932984400143297458208799,
  394048931577694501773131688838466295563979511641196531760, 4310155492132862575192418086079394399599033452920504425, 478910794162300853942611699894080664565844824941789255, 293336623606111746853838346243283193677525403598716941,
  393851421231720258906767121675960545172913878025369878532, 287354606082956606397999031321290864162719677314437133, 4405931987586821123977608358772094409873100227182133252, 6892904540624269404559716585480
]

private theorem localCoverage591 :
    indexedCliqueCoverage localPlan591 localIndex591 18038997960199 35113758687231 localTags591 = true := by decide +kernel

theorem localCovered591 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18038997960199 x) (upper : packedSubset x 35113758687231)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan591 localIndex591 localIndexSound591
    localCoverage591 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows591 kept (equal rfl ▸ correct) noClique

private def localKeys592 : List Nat := []

private def localRows592 : List LiftReceipt := []

private theorem alignedRows592 :
    localRows592.map (fun row => row.record.core) = localKeys592 := by rfl

private def localPlan592 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch9[14]'(by decide), batch22[36]'(by decide), batch22[39]'(by decide), batch22[40]'(by decide), batch22[42]'(by decide), batch22[43]'(by decide),
  batch22[47]'(by decide), batch22[48]'(by decide), batch22[59]'(by decide), batch22[60]'(by decide), batch22[61]'(by decide), batch22[62]'(by decide),
  batch22[63]'(by decide), batch23[0]'(by decide), batch23[1]'(by decide), batch23[2]'(by decide), batch23[3]'(by decide), batch23[7]'(by decide),
  batch23[20]'(by decide), batch23[21]'(by decide), batch23[22]'(by decide), batch23[24]'(by decide), batch23[25]'(by decide), batch23[26]'(by decide),
  batch23[36]'(by decide), batch23[37]'(by decide), batch23[46]'(by decide), batch23[47]'(by decide), batch24[30]'(by decide), batch24[31]'(by decide),
  batch24[32]'(by decide), batch24[48]'(by decide), batch24[49]'(by decide), batch24[50]'(by decide), batch25[0]'(by decide), batch25[1]'(by decide),
  batch26[12]'(by decide), batch26[13]'(by decide), batch26[15]'(by decide), batch26[29]'(by decide), batch26[30]'(by decide), batch26[48]'(by decide),
  batch26[49]'(by decide), batch26[51]'(by decide), batch27[10]'(by decide), batch27[11]'(by decide), batch30[14]'(by decide), batch30[15]'(by decide),
  batch32[59]'(by decide), batch32[60]'(by decide), batch35[61]'(by decide), batch35[62]'(by decide), batch40[15]'(by decide), batch41[27]'(by decide),
  batch41[30]'(by decide), batch64[44]'(by decide), batch64[48]'(by decide), batch64[52]'(by decide), batch65[4]'(by decide), batch65[5]'(by decide),
  batch65[6]'(by decide), batch65[7]'(by decide), batch65[8]'(by decide), batch65[9]'(by decide), batch65[10]'(by decide), batch65[11]'(by decide),
  batch65[12]'(by decide), batch65[13]'(by decide), batch65[25]'(by decide), batch65[39]'(by decide), batch70[12]'(by decide)
]
  ears := #[]
  accepted := localKeys592.contains
  exactCore := true

private def localIndex592 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626114583, 3, [9], 29⟩, ⟨18038997926735, 3, [1, 2, 8, 9], 35⟩, ⟨18038997927511, 2, [0, 2, 3, 8], 30⟩, ⟨18038997927527, 2, [0, 1, 3, 8], 29⟩, ⟨18038997927703, 2, [0, 3, 4, 8, 9], 30⟩, ⟨18038997927719, 2, [0, 3, 4, 8, 9], 29⟩,
  ⟨18038997930639, 3, [2, 4, 9], 33⟩, ⟨18038997930767, 3, [2, 4, 8], 33⟩, ⟨18038997959199, 2, [1, 2, 5, 8, 9], 30⟩, ⟨18038997959215, 2, [1, 2, 5, 8, 9], 29⟩, ⟨18038997959255, 2, [0, 3, 5, 8, 9], 30⟩, ⟨18038997959271, 2, [0, 3, 5, 8, 9], 29⟩,
  ⟨18038997959439, 3, [1, 2, 5], 35⟩, ⟨18038997959447, 2, [0, 2, 3, 5, 9], 30⟩, ⟨18038997959463, 3, [0, 1, 3, 7], 35⟩, ⟨18038997960215, 2, [2, 4, 8, 9], 30⟩, ⟨18038997960231, 2, [1, 4, 8, 9], 29⟩, ⟨18038997967399, 2, [0, 4, 5, 9], 28⟩,
  ⟨18038998059535, 2, [4, 5, 8, 9], 31⟩, ⟨18038998061583, 2, [2, 4, 8, 9], 31⟩, ⟨18038998065679, 2, [2, 4, 5, 9], 28⟩, ⟨18038998090255, 3, [2, 5, 7], 15⟩, ⟨18038998090263, 3, [0, 5, 7, 8], 20⟩, ⟨18038998090279, 3, [0, 5, 7, 8], 16⟩,
  ⟨18038998221351, 3, [0, 5, 7, 8], 28⟩, ⟨18038998319631, 3, [5, 7, 8], 32⟩, ⟨18038998483495, 2, [0, 1, 3, 5, 7], 26⟩, ⟨18038998581775, 3, [5, 7, 8], 30⟩, ⟨18039014736423, 2, [1, 4, 5, 9], 25⟩, ⟨18039014834703, 2, [1, 4, 5, 9], 25⟩,
  ⟨18039014834711, 2, [0, 4, 5, 8, 9], 25⟩, ⟨18039031513639, 2, [0, 3, 5, 8, 9], 24⟩, ⟨18039031611919, 2, [2, 3, 5, 8, 9], 24⟩, ⟨18039031611927, 3, [0, 5, 8, 9], 31⟩, ⟨18039065068047, 2, [1, 2, 3, 6, 8], 23⟩, ⟨17764187161127, 3, [9], 29⟩,
  ⟨18041145442831, 3, [2, 5, 7, 9], 26⟩, ⟨18041145442855, 2, [0, 5, 7, 9], 22⟩, ⟨18041145541143, 3, [0, 5, 7], 25⟩, ⟨18043292926503, 2, [0, 1, 3, 5, 7], 21⟩, ⟨18043293024783, 3, [5, 8, 9], 25⟩, ⟨18047587893775, 3, [2, 3, 7], 25⟩,
  ⟨18047587893799, 3, [0, 7, 9], 23⟩, ⟨18047587992087, 3, [0, 7, 9], 21⟩, ⟨17781299921447, 3, [0, 5, 7, 9], 21⟩, ⟨17781300019727, 3, [2, 5, 7, 9], 21⟩, ⟨18588753773095, 3, [1, 7, 8], 23⟩, ⟨18588753871375, 3, [2, 7, 8], 26⟩,
  ⟨19138509586983, 2, [0, 3, 5, 7, 8], 17⟩, ⟨19138509685263, 2, [2, 3, 5, 7, 8], 17⟩, ⟨19963143307815, 3, [1, 3, 8], 19⟩, ⟨19963143406095, 3, [1, 3, 8], 19⟩, ⟨26560213172751, 3, [2, 5, 8], 17⟩, ⟨17901559007895, 2, [0, 2, 3, 5, 9], 31⟩,
  ⟨17901559009943, 3, [0, 3, 5, 9], 33⟩, ⟨18038997959335, 2, [0, 1, 3, 5, 9], 30⟩, ⟨18038997926607, 3, [1, 2, 8, 9], 35⟩, ⟨18038998058575, 2, [1, 2, 5, 8, 9], 32⟩, ⟨18038998090295, 3, [0, 5, 7, 8], 36⟩, ⟨18038998090319, 3, [2, 5, 7, 8], 35⟩,
  ⟨18038997959311, 3, [1, 2, 5], 35⟩, ⟨18038997959319, 3, [0, 2, 3, 7], 35⟩, ⟨18038998091279, 3, [2, 5, 7, 8], 37⟩, ⟨18038998092311, 3, [0, 3, 7, 8], 36⟩, ⟨18038998092327, 3, [0, 3, 7, 8], 31⟩, ⟨18038998094359, 3, [0, 3, 7, 8], 39⟩,
  ⟨18038998094375, 3, [0, 3, 7, 8], 28⟩, ⟨18038997967383, 2, [0, 4, 5, 9], 29⟩, ⟨18038998221335, 3, [0, 5, 7, 8], 28⟩, ⟨18038998483479, 2, [0, 2, 3, 5, 7], 27⟩, ⟨18043292926487, 2, [0, 2, 3, 5, 7], 22⟩
]

private theorem localIndexSound592 : checkSeedIndex localPlan592 localIndex592 = true :=
  index_of_summary_map localPlan592 (by decide +kernel)

private def localTags592 : Array Nat :=
  #[
  1724076484021246247956089747778181889658148044409602058, 394521880724121436619776684703105598936145813297075585043, 394623626174685136574621473406419115789704606768589443122, 394426088060625811235017223023086799065664396020033064977,
  478910795165851763659410766710572473741210153596096555, 3831295851486814617343983044943342565509482891107762189, 396156143638454703509489178082492916775817696586022649897, 478910702595438367592796373986898816069806861290967076,
  398071792294791424494127069845035449019864603357074030638, 478910702594044549739855049925021747053888986457309187, 772235634209346463521582975388146912370122232649416750, 287354606081560066618433621941532673632733574753157123,
  394144778316483092312945187234822008094972999422458527748, 4405931987586821123977925429849462404066381374259724291, 766258092557265262649422674023747188397694054754029623, 393372516375199668638530463620037101820778989042222235651,
  1149475514034630850552811175240373481314743977632665610, 383128361468065210017307731195967887153699640517787654, 397401316635108201141627339667986489865609047115144495109, 383128269899792572193435847893134411891394146042318866,
  392420640450283722664146489376264719513170576177808408581, 766258001078234398100270656661727437877062770291310600, 393659859289112022799472653608463696324560176286953373699, 670615964042511727478000082473641688698310378872639501,
  4405931987586821145297496568675459370386926790361939976, 9775671782324278131726481222538369541774271959257452555, 398263287007454614317144931551407039705010408973706985483, 4405931987586821123977925825979394476990841016021155843,
  766258092557262200061389713850762569369452933802823696, 392606268604766724209351293117122451216883578412726484995, 14271468583523929050291316909075731114113083662271582210, 293355623328096248038696712445827376369585040432431116,
  393851421231720258906767121675960545080678750281938567172, 287354606082955925807303309010877227949164364412620815, 392516411100513039198658361932297427326974688504423186436, 639956619265
]

private theorem localCoverage592 :
    indexedCliqueCoverage localPlan592 localIndex592 18038998090247 35113758818303 localTags592 = true := by decide +kernel

theorem localCovered592 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18038998090247 x) (upper : packedSubset x 35113758818303)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan592 localIndex592 localIndexSound592
    localCoverage592 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows592 kept (equal rfl ▸ correct) noClique

private def localKeys593 : List Nat := []

private def localRows593 : List LiftReceipt := []

private theorem alignedRows593 :
    localRows593.map (fun row => row.record.core) = localKeys593 := by rfl

private def localPlan593 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  
]
  ears := #[]
  accepted := localKeys593.contains
  exactCore := true

private def localIndex593 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound593 : checkSeedIndex localPlan593 localIndex593 = true :=
  index_of_summary_map localPlan593 (by decide +kernel)

private def localTags593 : Array Nat :=
  #[
  511104057361
]

private theorem localCoverage593 :
    indexedCliqueCoverage localPlan593 localIndex593 18038998024711 35113758883839 localTags593 = true := by decide +kernel

theorem localCovered593 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18038998024711 x) (upper : packedSubset x 35113758883839)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan593 localIndex593 localIndexSound593
    localCoverage593 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows593 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8
end

section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys594 : List Nat := []

private def localRows594 : List LiftReceipt := []

private theorem alignedRows594 :
    localRows594.map (fun row => row.record.core) = localKeys594 := by rfl

private def localPlan594 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  
]
  ears := #[]
  accepted := localKeys594.contains
  exactCore := true

private def localIndex594 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound594 : checkSeedIndex localPlan594 localIndex594 = true :=
  index_of_summary_map localPlan594 (by decide +kernel)

private def localTags594 : Array Nat :=
  #[
  46
]

private theorem localCoverage594 :
    indexedCliqueCoverage localPlan594 localIndex594 18039006315015 35113767035399 localTags594 = true := by decide +kernel

theorem localCovered594 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18039006315015 x) (upper : packedSubset x 35113767035399)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan594 localIndex594 localIndexSound594
    localCoverage594 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows594 kept (equal rfl ▸ correct) noClique

private def localKeys595 : List Nat := [18039006315047, 18039006839335, 18039023092263, 18039039869479, 18039073423911, 18041153798695, 18041187353127, 18043301282343, 18047596249639, 18047629804071, 18049743733287, 18049777287719, 19138517942823, 19138551497255, 19140665426471, 19140698980903, 19147107877415, 19147141431847, 19149255361063, 19149288915495, 20238029570599, 20238096679463, 21337541198375, 22437052826151, 22437086380583, 22439200309799, 22439233864231, 22445642760743, 22445676315175, 22447790244391, 22447823798823, 23536564453927, 23536598008359, 23538711937575, 23538745492007, 23545154388519, 23545187942951, 23547301872167, 23547335426599, 24636076081703]

private def localRows595 : List LiftReceipt := [liftRows193[24]'(by decide), liftRows194[31]'(by decide), liftRows194[30]'(by decide), liftRows194[14]'(by decide), liftRows194[12]'(by decide), liftRows194[4]'(by decide), liftRows194[22]'(by decide), liftRows194[3]'(by decide), liftRows193[31]'(by decide), liftRows194[18]'(by decide), liftRows194[8]'(by decide), liftRows194[26]'(by decide), liftRows193[28]'(by decide), liftRows194[16]'(by decide), liftRows194[6]'(by decide), liftRows194[24]'(by decide), liftRows194[1]'(by decide), liftRows194[20]'(by decide), liftRows194[10]'(by decide), liftRows194[28]'(by decide), liftRows193[26]'(by decide), liftRows194[13]'(by decide), liftRows193[30]'(by decide), liftRows193[25]'(by decide), liftRows194[15]'(by decide), liftRows194[5]'(by decide), liftRows194[23]'(by decide), liftRows194[0]'(by decide), liftRows194[19]'(by decide), liftRows194[9]'(by decide), liftRows194[27]'(by decide), liftRows193[29]'(by decide), liftRows194[17]'(by decide), liftRows194[7]'(by decide), liftRows194[25]'(by decide), liftRows194[2]'(by decide), liftRows194[21]'(by decide), liftRows194[11]'(by decide), liftRows194[29]'(by decide), liftRows193[27]'(by decide)]

private theorem alignedRows595 :
    localRows595.map (fun row => row.record.core) = localKeys595 := by rfl

private def localPlan595 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch24[37]'(by decide), batch25[6]'(by decide), batch25[9]'(by decide), batch26[19]'(by decide), batch26[22]'(by decide), batch26[36]'(by decide),
  batch26[40]'(by decide), batch26[53]'(by decide), batch26[56]'(by decide), batch27[0]'(by decide), batch27[16]'(by decide), batch27[20]'(by decide),
  batch30[20]'(by decide), batch36[3]'(by decide), batch36[5]'(by decide), batch36[10]'(by decide), batch36[12]'(by decide), batch38[14]'(by decide),
  batch38[16]'(by decide), batch40[18]'(by decide), batch40[25]'(by decide), batch40[29]'(by decide), batch41[1]'(by decide), batch67[8]'(by decide),
  batch67[12]'(by decide), batch67[28]'(by decide), batch69[48]'(by decide), batch70[22]'(by decide), batch70[31]'(by decide), batch70[50]'(by decide),
  batch71[15]'(by decide), batch77[10]'(by decide), batch77[14]'(by decide), batch77[25]'(by decide), batch77[48]'(by decide), batch79[34]'(by decide),
  batch79[61]'(by decide), batch83[32]'(by decide), batch83[53]'(by decide), batch85[16]'(by decide), batch88[33]'(by decide), batch98[5]'(by decide),
  batch98[9]'(by decide)
]
  ears := #[]
  accepted := localKeys595.contains
  exactCore := true

private def localIndex595 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨18039015227943, 3, [0, 5, 8], 26⟩, ⟨18039065559591, 3, [3, 4, 5, 6], 30⟩, ⟨18039081812519, 3, [0, 6, 8], 24⟩, ⟨18041145934375, 3, [0, 4, 5, 9], 23⟩, ⟨18041212518951, 3, [0, 6, 7], 26⟩, ⟨18043309670951, 3, [5, 6, 9], 24⟩,
  ⟨18043360002599, 3, [0, 3, 6], 24⟩, ⟨17772710478375, 3, [5, 6, 7, 9], 25⟩, ⟨18047604638247, 3, [4, 7, 8], 21⟩, ⟨18051882828327, 3, [0, 6, 7, 9], 21⟩, ⟨17781308277287, 3, [0, 3, 7, 9], 21⟩, ⟨17781333443111, 3, [5, 7, 8, 9], 25⟩,
  ⟨18588762128935, 3, [1, 3, 8], 21⟩, ⟨19963143799335, 3, [0, 5, 7], 17⟩, ⟨19963176829479, 3, [0, 1, 8, 9], 18⟩, ⟨20240168665639, 3, [0, 4, 9], 19⟩, ⟨20242316149287, 3, [1, 6, 7], 18⟩, ⟨22437061214759, 3, [1, 4, 8], 17⟩,
  ⟨22162233639463, 2, [0, 1, 6, 7, 8], 15⟩, ⟨26835099337255, 3, [0, 3, 8], 15⟩, ⟨26562360525351, 3, [0, 4, 8], 17⟩, ⟨26568802976295, 2, [0, 1, 6, 8, 9], 14⟩, ⟨31233137459751, 3, [0, 1, 7, 8], 17⟩, ⟨18039040393767, 3, [0, 3, 5, 8], 35⟩,
  ⟨18039056646695, 3, [0, 3, 6, 8], 31⟩, ⟨18039106978343, 3, [0, 6, 8], 24⟩, ⟨18041170575911, 3, [0, 6, 7, 8], 25⟩, ⟨17768423899687, 3, [0, 3, 5], 17⟩, ⟨17768456929831, 3, [0, 3, 5, 6], 41⟩, ⟨17770570859047, 3, [0, 6, 7, 9], 31⟩,
  ⟨17772785451559, 3, [0, 3, 4, 6], 30⟩, ⟨19138518467111, 3, [0, 1, 3, 5], 27⟩, ⟨18863656813095, 3, [0, 6, 8], 24⟩, ⟨19138585051687, 3, [0, 3, 8], 19⟩, ⟨18867935003175, 3, [0, 3, 5], 23⟩, ⟨20238046347815, 3, [6, 7, 8], 19⟩,
  ⟨19971741598247, 3, [0, 3, 4, 6], 26⟩, ⟨22162175443495, 3, [0, 5, 7, 8], 27⟩, ⟨22441339404839, 3, [0, 5, 8, 9], 31⟩, ⟨25735579320871, 3, [1, 7, 8], 21⟩, ⟨28759303406119, 3, [0, 1, 6, 8], 17⟩, ⟨26835132891687, 3, [0, 3, 6, 8], 30⟩,
  ⟨27934610965031, 3, [0, 3, 8], 24⟩
]

private theorem localIndexSound595 : checkSeedIndex localPlan595 localIndex595 = true :=
  index_of_summary_map localPlan595 (by decide +kernel)

private def localTags595 : Array Nat :=
  #[
  4022860717232131899340382847367440085295850725666455571, 4501768587631536235701158759703657299456730153788309547, 4501768496801986331622435111375737997765250553777557526, 394138765607981691647083646433282359413357060528011677738,
  394330327550591314405054796654754084727992253923625730091, 394138765607981691647083646433282359412210612939277471780, 3927078284404074068174510355489192702919589745419882534, 4501768496800599021514315569733747593652585170337464362,
  4022860717232131899340705548601017588559151230486253588, 394234546579285809700731365665257640112684458347787649067, 3735507572652208823696229861413576712274680915132612651, 394048960716961822976550789102191248127066601093564268584,
  3735507572652208823695905105168177077160954838846804001, 4022860807997552869202190197788902878451889872558424104, 3831295851488200608588577199314806848105697502450090027, 4118643150061573339805112686480812206263244638422433833,
  3256601254609072935961846420477320866686546388003913775, 3933026686988153441183966404494657001845061369964527655, 3735507663484531029423599790718575959418775806872846378, 4022860808019853274118353899993184059169545431470899240,
  2400547222820062751862351615686457442251583426164359211, 394138765607981691647083646433282359412210595441313513498, 2394559450522711999343736037845313272686355122984521745, 394138765607981691647083646433282359412210595441313513498,
  394905004609337908834366271464814788415332752287429627941, 1393817962303526988584548047328967997198352
]

private theorem localCoverage595 :
    indexedCliqueCoverage localPlan595 localIndex595 18039006315047 35113766765095 localTags595 = true := by decide +kernel

theorem localCovered595 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18039006315047 x) (upper : packedSubset x 35113766765095)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan595 localIndex595 localIndexSound595
    localCoverage595 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows595 kept (equal rfl ▸ correct) noClique

private def localKeys596 : List Nat := [18039006577191, 18039040131623, 18041154060839, 18041187615271, 18047596511783, 18047630066215, 18049743995431, 18049777549863, 19138518204967, 19138551759399, 19140665688615, 19140699243047, 19147108139559, 19147141693991, 19149255623207, 19149289177639, 22437053088295, 22437086642727, 22439200571943, 22439234126375, 22445643022887, 22445676577319, 22447790506535, 22447824060967, 23536564716071, 23536598270503, 23538712199719, 23538745754151, 23545154650663, 23545188205095, 23547302134311, 23547335688743]

private def localRows596 : List LiftReceipt := [liftRows195[0]'(by decide), liftRows195[16]'(by decide), liftRows195[8]'(by decide), liftRows195[24]'(by decide), liftRows195[4]'(by decide), liftRows195[20]'(by decide), liftRows195[12]'(by decide), liftRows195[28]'(by decide), liftRows195[2]'(by decide), liftRows195[18]'(by decide), liftRows195[10]'(by decide), liftRows195[26]'(by decide), liftRows195[6]'(by decide), liftRows195[22]'(by decide), liftRows195[14]'(by decide), liftRows195[30]'(by decide), liftRows195[1]'(by decide), liftRows195[17]'(by decide), liftRows195[9]'(by decide), liftRows195[25]'(by decide), liftRows195[5]'(by decide), liftRows195[21]'(by decide), liftRows195[13]'(by decide), liftRows195[29]'(by decide), liftRows195[3]'(by decide), liftRows195[19]'(by decide), liftRows195[11]'(by decide), liftRows195[27]'(by decide), liftRows195[7]'(by decide), liftRows195[23]'(by decide), liftRows195[15]'(by decide), liftRows195[31]'(by decide)]

private theorem alignedRows596 :
    localRows596.map (fun row => row.record.core) = localKeys596 := by rfl

private def localPlan596 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch25[5]'(by decide), batch26[32]'(by decide), batch27[16]'(by decide), batch27[20]'(by decide), batch30[20]'(by decide), batch36[1]'(by decide),
  batch40[18]'(by decide), batch40[25]'(by decide), batch40[29]'(by decide), batch41[1]'(by decide), batch66[34]'(by decide), batch66[47]'(by decide),
  batch72[25]'(by decide), batch74[42]'(by decide), batch87[12]'(by decide), batch88[8]'(by decide), batch98[9]'(by decide)
]
  ears := #[]
  accepted := localKeys596.contains
  exactCore := true

private def localIndex596 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17764187390503, 2, [0, 2, 4, 5, 6], 23⟩, ⟨18043293155879, 3, [0, 7, 8, 9], 35⟩, ⟨17781308277287, 3, [0, 3, 7, 9], 21⟩, ⟨17781333443111, 3, [5, 7, 8, 9], 25⟩, ⟨18588762128935, 3, [1, 3, 8], 21⟩, ⟨20238021444135, 3, [1, 4, 8], 21⟩,
  ⟨26835099337255, 3, [0, 3, 8], 15⟩, ⟨26562360525351, 3, [0, 4, 8], 17⟩, ⟨26568802976295, 2, [0, 1, 6, 8, 9], 14⟩, ⟨31233137459751, 3, [0, 1, 7, 8], 17⟩, ⟨18039007101479, 3, [0, 3, 5, 8], 43⟩, ⟨18039023354407, 3, [0, 5, 6, 8], 26⟩,
  ⟨17789890085415, 3, [0, 2, 5, 7], 25⟩, ⟨18590901486119, 3, [1, 4, 7], 22⟩, ⟨26835124765223, 3, [0, 5, 8], 19⟩, ⟨27659724931623, 3, [4, 7, 8], 16⟩, ⟨27934610965031, 3, [0, 3, 8], 24⟩
]

private theorem localIndexSound596 : checkSeedIndex localPlan596 localIndex596 = true :=
  index_of_summary_map localPlan596 (by decide +kernel)

private def localTags596 : Array Nat :=
  #[
  4022860717232131899340382847367440085295850725666455571, 393755641722765219432494381426978245166144465455614459947, 4118643150060188369397556852765570403111033647284551723, 4124579769844831989105162167397037577337246334295998511,
  3927078284404074068174510355479521148786468197977554991, 4501768496800599021462391571182286631927513791253381162, 4022860717232131899340704914766045883418966811734642695, 393085174923636393056962604602598775972491652464779395115,
  3160818821779622329021435058506634733696149940947845163, 392803762783457531042266109223061794960698779020407799842, 3262542349484246697472927594427825910186738821177671721, 3933013533205808520675334142894783764854053005972471847,
  3070978945352072173747909225202472967577218260188987434, 393659860751462483265569882937237335971762738393337954337, 392612193623749713222589836050537596842006444117856948229, 392803761321955893711332037238225753278644576386499936290,
  392420630219818242704504215832216909329655512149929885737, 17635404877824
]

private theorem localCoverage596 :
    indexedCliqueCoverage localPlan596 localIndex596 18039006577191 35113767027239 localTags596 = true := by decide +kernel

theorem localCovered596 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18039006577191 x) (upper : packedSubset x 35113767027239)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan596 localIndex596 localIndexSound596
    localCoverage596 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows596 kept (equal rfl ▸ correct) noClique

private def localKeys597 : List Nat := []

private def localRows597 : List LiftReceipt := []

private theorem alignedRows597 :
    localRows597.map (fun row => row.record.core) = localKeys597 := by rfl

private def localPlan597 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch24[8]'(by decide)
]
  ears := #[]
  accepted := localKeys597.contains
  exactCore := true

private def localIndex597 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨18039006323239, 3, [0, 3, 4, 8], 31⟩
]

private theorem localIndexSound597 : checkSeedIndex localPlan597 localIndex597 = true :=
  index_of_summary_map localPlan597 (by decide +kernel)

private def localTags597 : Array Nat :=
  #[
  4096
]

private theorem localCoverage597 :
    indexedCliqueCoverage localPlan597 localIndex597 18039006323239 35113767035431 localTags597 = true := by decide +kernel

theorem localCovered597 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18039006323239 x) (upper : packedSubset x 35113767035431)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan597 localIndex597 localIndexSound597
    localCoverage597 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows597 kept (equal rfl ▸ correct) noClique

private def localKeys598 : List Nat := [18039006315031, 18039006577175, 18039023092247, 18039039869463, 18039040131607, 18041153798679, 18041154060823, 18041187353111, 18041187615255, 18047596249623, 18047596511767, 18047629804055, 18047630066199, 18049743733271, 18049743995415, 18049777287703, 18049777549847, 19138517942807, 19138518204951, 19138551497239, 19138551759383, 19140665426455, 19140665688599, 19140698980887, 19140699243031, 19147107877399, 19147108139543, 19147141431831, 19147141693975, 19149255361047, 19149255623191, 19149288915479, 19149289177623, 22437052826135, 22437053088279, 22437086380567, 22437086642711, 22439200309783, 22439200571927, 22439233864215, 22439234126359, 22445642760727, 22445643022871, 22445676315159, 22445676577303, 22447790244375, 22447790506519, 22447823798807, 22447824060951, 23536564453911, 23536564716055, 23536598008343, 23536598270487, 23538711937559, 23538712199703, 23538745491991, 23538745754135, 23545154388503, 23545154650647, 23545187942935, 23545188205079, 23547301872151, 23547302134295, 23547335426583, 23547335688727]

private def localRows598 : List LiftReceipt := [liftRows196[0]'(by decide), liftRows197[1]'(by decide), liftRows197[0]'(by decide), liftRows196[16]'(by decide), liftRows197[17]'(by decide), liftRows196[8]'(by decide), liftRows197[9]'(by decide), liftRows196[24]'(by decide), liftRows197[25]'(by decide), liftRows196[4]'(by decide), liftRows197[5]'(by decide), liftRows196[20]'(by decide), liftRows197[21]'(by decide), liftRows196[12]'(by decide), liftRows197[13]'(by decide), liftRows196[28]'(by decide), liftRows197[29]'(by decide), liftRows196[2]'(by decide), liftRows197[3]'(by decide), liftRows196[18]'(by decide), liftRows197[19]'(by decide), liftRows196[10]'(by decide), liftRows197[11]'(by decide), liftRows196[26]'(by decide), liftRows197[27]'(by decide), liftRows196[6]'(by decide), liftRows197[7]'(by decide), liftRows196[22]'(by decide), liftRows197[23]'(by decide), liftRows196[14]'(by decide), liftRows197[15]'(by decide), liftRows196[30]'(by decide), liftRows197[31]'(by decide), liftRows196[1]'(by decide), liftRows197[2]'(by decide), liftRows196[17]'(by decide), liftRows197[18]'(by decide), liftRows196[9]'(by decide), liftRows197[10]'(by decide), liftRows196[25]'(by decide), liftRows197[26]'(by decide), liftRows196[5]'(by decide), liftRows197[6]'(by decide), liftRows196[21]'(by decide), liftRows197[22]'(by decide), liftRows196[13]'(by decide), liftRows197[14]'(by decide), liftRows196[29]'(by decide), liftRows197[30]'(by decide), liftRows196[3]'(by decide), liftRows197[4]'(by decide), liftRows196[19]'(by decide), liftRows197[20]'(by decide), liftRows196[11]'(by decide), liftRows197[12]'(by decide), liftRows196[27]'(by decide), liftRows197[28]'(by decide), liftRows196[7]'(by decide), liftRows197[8]'(by decide), liftRows196[23]'(by decide), liftRows197[24]'(by decide), liftRows196[15]'(by decide), liftRows197[16]'(by decide), liftRows196[31]'(by decide), liftRows198[0]'(by decide)]

private theorem alignedRows598 :
    localRows598.map (fun row => row.record.core) = localKeys598 := by rfl

private def localPlan598 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[34]'(by decide), batch0[62]'(by decide), batch1[0]'(by decide), batch1[31]'(by decide), batch1[33]'(by decide), batch18[34]'(by decide),
  batch18[43]'(by decide), batch18[45]'(by decide), batch19[22]'(by decide), batch19[24]'(by decide), batch20[31]'(by decide), batch22[30]'(by decide),
  batch24[7]'(by decide), batch24[16]'(by decide), batch25[7]'(by decide), batch26[35]'(by decide), batch28[24]'(by decide), batch28[45]'(by decide),
  batch29[29]'(by decide), batch29[55]'(by decide), batch30[19]'(by decide), batch31[21]'(by decide), batch34[12]'(by decide), batch34[23]'(by decide),
  batch34[24]'(by decide), batch35[10]'(by decide), batch36[4]'(by decide), batch36[27]'(by decide), batch38[48]'(by decide), batch40[17]'(by decide),
  batch58[53]'(by decide), batch62[43]'(by decide), batch63[50]'(by decide), batch64[26]'(by decide), batch66[33]'(by decide), batch66[46]'(by decide),
  batch66[48]'(by decide), batch67[11]'(by decide), batch69[47]'(by decide), batch71[52]'(by decide), batch79[60]'(by decide), batch83[33]'(by decide)
]
  ears := #[]
  accepted := localKeys598.contains
  exactCore := true

private def localIndex598 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17918747230743, 3, [0, 7, 8, 9], 19⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨26699799478807, 3, [0, 4, 8], 17⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17905879106071, 3, [0, 5, 6, 9], 37⟩,
  ⟨17905887756823, 3, [5, 7, 8, 9], 39⟩, ⟨17905895883287, 3, [0, 5, 8, 9], 23⟩, ⟨17908001686039, 3, [4, 5, 7, 9], 31⟩, ⟨17908009812503, 3, [0, 7, 9], 23⟩, ⟨17910174073367, 3, [0, 4, 8, 9], 34⟩, ⟨17927329038871, 3, [0, 1, 5, 7], 25⟩,
  ⟨18039006323223, 3, [0, 3, 4, 8], 39⟩, ⟨18039006839319, 3, [0, 5, 6, 9], 25⟩, ⟨18039073423895, 3, [0, 6, 8, 9], 25⟩, ⟨18043301282327, 3, [0, 3, 5], 21⟩, ⟨18451323437591, 3, [0, 4, 9], 20⟩, ⟨18451356729879, 3, [0, 6, 9], 20⟩,
  ⟨18453470659095, 3, [1, 4, 8, 9], 28⟩, ⟨18459913110039, 3, [4, 8, 9], 20⟩, ⟨18588762128919, 2, [0, 2, 3, 4, 8], 18⟩, ⟨19001095766551, 2, [0, 2, 6, 8, 9], 17⟩, ⟨20100590879255, 2, [0, 1, 4, 6], 16⟩, ⟨20100607394327, 3, [6, 8, 9], 21⟩,
  ⟨20100615782935, 3, [0, 2, 8, 9], 18⟩, ⟨20102738100759, 2, [0, 4, 6, 8, 9], 16⟩, ⟨20238029570583, 3, [0, 6, 8], 14⟩, ⟨21200102244887, 3, [6, 8, 9], 27⟩, ⟨24223759221271, 2, [0, 2, 6, 8, 9], 15⟩, ⟨26835099337239, 3, [0, 8, 9], 19⟩,
  ⟨17905862590999, 3, [0, 7, 9], 27⟩, ⟨17918747492887, 3, [0, 5, 7, 9], 23⟩, ⟨17920894714391, 3, [0, 7, 8, 9], 31⟩, ⟨17927337165335, 3, [0, 7, 8, 9], 39⟩, ⟨18039007101463, 3, [0, 5, 8, 9], 43⟩, ⟨18039023354391, 3, [4, 8, 9], 26⟩,
  ⟨18039015227927, 3, [0, 5, 8], 26⟩, ⟨18039056646679, 3, [6, 8, 9], 26⟩, ⟨18041170575895, 3, [0, 6, 7, 8], 29⟩, ⟨18056186184215, 2, [0, 3, 7, 8, 9], 20⟩, ⟨20109180551703, 3, [4, 6, 8, 9], 31⟩, ⟨22437061214743, 3, [2, 4, 8], 17⟩
]

private theorem localIndexSound598 : checkSeedIndex localPlan598 localIndex598 = true :=
  index_of_summary_map localPlan598 (by decide +kernel)

private def localTags598 : Array Nat :=
  #[
  3831295851486814617343983044943342565509482891107762189, 395102530940194995634154634265802906308958720240527212585, 392420655065658295908344911454310003294494011089780019228, 396156089471593476265358479357943584442164367607229513762,
  393761607663258827340037802403579682473388653947598274601, 4501768587274724312524668784513921888856005168303505440, 394048938884799883918587759803693528482774794140504363011, 392606270067117183314319051672317644554526425519763886112,
  395389862253038070912152138142267971812968815951386054681, 4118643150060188369397556847851211903877053527530278921, 4124610461379215938066444444801494597234962611100778543, 4501768496800599000376152045404252428092248992073449519,
  4501768587297025057723199407655532870987544201037287428, 4022860717232131899340382847367515201583902534221369348, 392606270067115802788725622661943347494535137603378675755, 4118643150060188369397556852765570642924336190942281771,
  4124573923838282665493489352681885154810483999221415983, 3160818821779622307883595577371419477396986055448854575, 394240494981848977382316834212514088692032493974993698850, 2394559359067367509702302973970625898979930710446051367,
  395096575321022872183557613325251302651972307392678264858, 395096575321024261556492905535836947026794542323549012011, 4124573923838282665493489347748183972731857368706453526, 394432031988119351299705338952399486610593303609915736111,
  4501768496800599000376152045404177440928890008558571536, 4501768587274724312524668784513997115821126217135493123, 392606270067115802788725299406132050229744232397517754397, 392702051038421301708248815282453002343025076543557664811,
  3831295851486814617343983044943417663353042425766613014, 4118643150061576062105586428856798681862300652878299177, 3927078284404074089281520336352041596393479128817139759, 4501768496800599021550660380092891158818675023288139818,
  3735507572652208844834068233360561545545689769282572292, 4022860808175961212767003629471090055141494720188448808, 3831295851488197886360796246792070701732024127314657323, 4118643150061576061975779007393427529980436401909006377,
  395581449040616623716432326358439677256188416869091508271, 4108
]

private theorem localCoverage598 :
    indexedCliqueCoverage localPlan598 localIndex598 18039006315031 35113767035415 localTags598 = true := by decide +kernel

theorem localCovered598 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18039006315031 x) (upper : packedSubset x 35113767035415)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan598 localIndex598 localIndexSound598
    localCoverage598 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows598 kept (equal rfl ▸ correct) noClique

private def localKeys599 : List Nat := [18039006315063, 18039006577207, 18039039869495, 18039040131639, 18041153798711, 18041154060855, 18041187353143, 18041187615287, 18047596249655, 18047596511799, 18047629804087, 18047630066231, 18049743733303, 18049743995447, 18049777287735, 18049777549879, 19138517942839, 19138518204983, 19138551497271, 19138551759415, 19140665426487, 19140665688631, 19140698980919, 19140699243063, 19147107877431, 19147108139575, 19147141431863, 19147141694007, 19149255361079, 19149255623223, 19149288915511, 19149289177655, 22437052826167, 22437053088311, 22437086380599, 22437086642743, 22439200309815, 22439200571959, 22439233864247, 22439234126391, 22445642760759, 22445643022903, 22445676315191, 22445676577335, 22447790244407, 22447790506551, 22447823798839, 22447824060983, 23536564453943, 23536564716087, 23536598008375, 23536598270519, 23538711937591, 23538712199735, 23538745492023, 23538745754167, 23545154388535, 23545154650679, 23545187942967, 23545188205111, 23547301872183, 23547302134327, 23547335426615, 23547335688759]

private def localRows599 : List LiftReceipt := [liftRows198[1]'(by decide), liftRows199[1]'(by decide), liftRows198[17]'(by decide), liftRows199[17]'(by decide), liftRows198[9]'(by decide), liftRows199[9]'(by decide), liftRows198[25]'(by decide), liftRows199[25]'(by decide), liftRows198[5]'(by decide), liftRows199[5]'(by decide), liftRows198[21]'(by decide), liftRows199[21]'(by decide), liftRows198[13]'(by decide), liftRows199[13]'(by decide), liftRows198[29]'(by decide), liftRows199[29]'(by decide), liftRows198[3]'(by decide), liftRows199[3]'(by decide), liftRows198[19]'(by decide), liftRows199[19]'(by decide), liftRows198[11]'(by decide), liftRows199[11]'(by decide), liftRows198[27]'(by decide), liftRows199[27]'(by decide), liftRows198[7]'(by decide), liftRows199[7]'(by decide), liftRows198[23]'(by decide), liftRows199[23]'(by decide), liftRows198[15]'(by decide), liftRows199[15]'(by decide), liftRows198[31]'(by decide), liftRows199[31]'(by decide), liftRows198[2]'(by decide), liftRows199[2]'(by decide), liftRows198[18]'(by decide), liftRows199[18]'(by decide), liftRows198[10]'(by decide), liftRows199[10]'(by decide), liftRows198[26]'(by decide), liftRows199[26]'(by decide), liftRows198[6]'(by decide), liftRows199[6]'(by decide), liftRows198[22]'(by decide), liftRows199[22]'(by decide), liftRows198[14]'(by decide), liftRows199[14]'(by decide), liftRows198[30]'(by decide), liftRows199[30]'(by decide), liftRows198[4]'(by decide), liftRows199[4]'(by decide), liftRows198[20]'(by decide), liftRows199[20]'(by decide), liftRows198[12]'(by decide), liftRows199[12]'(by decide), liftRows198[28]'(by decide), liftRows199[28]'(by decide), liftRows198[8]'(by decide), liftRows199[8]'(by decide), liftRows198[24]'(by decide), liftRows199[24]'(by decide), liftRows198[16]'(by decide), liftRows199[16]'(by decide), liftRows199[0]'(by decide), liftRows200[0]'(by decide)]

private theorem alignedRows599 :
    localRows599.map (fun row => row.record.core) = localKeys599 := by rfl

private def localPlan599 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[34]'(by decide), batch1[0]'(by decide), batch1[31]'(by decide), batch1[33]'(by decide), batch17[56]'(by decide), batch18[45]'(by decide),
  batch19[24]'(by decide), batch22[30]'(by decide), batch24[7]'(by decide), batch25[7]'(by decide), batch27[16]'(by decide), batch28[24]'(by decide),
  batch28[45]'(by decide), batch29[29]'(by decide), batch29[55]'(by decide), batch30[19]'(by decide), batch34[12]'(by decide), batch34[24]'(by decide),
  batch35[10]'(by decide), batch35[31]'(by decide), batch36[27]'(by decide), batch39[23]'(by decide), batch40[17]'(by decide), batch40[59]'(by decide),
  batch62[43]'(by decide), batch63[50]'(by decide), batch66[27]'(by decide), batch66[42]'(by decide), batch67[11]'(by decide), batch70[19]'(by decide),
  batch79[26]'(by decide), batch94[55]'(by decide)
]
  ears := #[]
  accepted := localKeys599.contains
  exactCore := true

private def localIndex599 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨26699799478807, 3, [0, 4, 8], 17⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17905854202423, 3, [0, 5, 7, 9], 39⟩, ⟨17905895883287, 3, [0, 5, 8, 9], 23⟩,
  ⟨17908009812503, 3, [0, 7, 9], 23⟩, ⟨17927329038871, 3, [0, 1, 5, 7], 25⟩, ⟨18039006323223, 3, [0, 3, 4, 8], 39⟩, ⟨18039073423895, 3, [0, 6, 8, 9], 25⟩, ⟨17781308277287, 3, [0, 3, 7, 9], 21⟩, ⟨18451323437591, 3, [0, 4, 9], 20⟩,
  ⟨18451356729879, 3, [0, 6, 9], 20⟩, ⟨18453470659095, 3, [1, 4, 8, 9], 28⟩, ⟨18459913110039, 3, [4, 8, 9], 20⟩, ⟨18588762128919, 2, [0, 2, 3, 4, 8], 18⟩, ⟨20100590879255, 2, [0, 1, 4, 6], 16⟩, ⟨20100615782935, 3, [0, 2, 8, 9], 18⟩,
  ⟨20102738100759, 2, [0, 4, 6, 8, 9], 16⟩, ⟨20109172163127, 3, [4, 6, 7], 19⟩, ⟨21200102244887, 3, [6, 8, 9], 27⟩, ⟨26697660383799, 3, [0, 1, 8, 9], 17⟩, ⟨26835099337239, 3, [0, 8, 9], 19⟩, ⟨31095698506295, 3, [0, 1, 7, 8], 22⟩,
  ⟨17918747492887, 3, [0, 5, 7, 9], 23⟩, ⟨17920894714391, 3, [0, 7, 8, 9], 31⟩, ⟨18039006839351, 3, [0, 5, 6, 9], 33⟩, ⟨18039023092279, 3, [0, 3, 4, 8], 25⟩, ⟨18039056646679, 3, [6, 8, 9], 26⟩, ⟨18043301282327, 3, [0, 3, 8, 9], 39⟩,
  ⟨20100590617143, 3, [0, 6, 9], 26⟩, ⟨18039023354407, 3, [0, 4, 5, 8], 35⟩
]

private theorem localIndexSound599 : checkSeedIndex localPlan599 localIndex599 = true :=
  index_of_summary_map localPlan599 (by decide +kernel)

private def localTags599 : Array Nat :=
  #[
  3831295851486814617343983044943342565509482891107762189, 4118643150061578784322983421496227620256963546713817129, 3927078284404074089323058631989739703944203657880600623, 4501768496800599021535083410289124161668464465779818538,
  3735507572652208844953491694924909084858390462052634627, 4022860808086749044348974271565224745116885987248111656, 3831295851488200608593769813085991732791578205451386923, 4118643150061574700841119026781038811959988031087837225,
  2969248201016185166180269254006017142930146512588701743, 4501768587676137726098220001061564817763675675411152928, 393474245749890703100960871915884102861441064242427006997, 392606270067117183314319051672317644554526425519763886081,
  392420647757993995190099066129463607566120600695059582995, 4124571000835008003687652940378518540165800472977870853, 394048934409932351041461741205392525105096521552902881327, 4501768587274724312524668784513921888856005168569847821,
  393570023797767832334030348931915227848912800573293727747, 2969248110027757063384222565754622402991846648480337921, 4501768587676137726098220001061564817763675675411152928, 393378458932580035723701802411947877672332814423560294421,
  392606270067117183314319051672317644554526425519763886090, 392995333585729500531189323772078830636887034419854512144, 4124571000835008003687652940378518540165800472977870852, 393857372467324114934166947826998736457144179154039996463,
  4501768587274724312524668784513921888856005168571355149, 393570020874764557672224512524545562416346761261428510723, 4022860717232131899340382847367440085295868210745446407, 394426108521894045808026159122882009126540367594248929323,
  4118643150060188369397556852764361680208700109493305387, 4124572462336645334590571148986172087704188607006965807, 3927078284404074068174510355483147907801664283780251695, 4501768496800599021519508025048607449810635278684717098,
  4022860717232131899340704835548763904447316016405090326, 392606270067115802788725622028118047380420436855027073067, 5998094644682100515791997980419024409108787525255211
]

private theorem localCoverage599 :
    indexedCliqueCoverage localPlan599 localIndex599 18039006315063 35113767035447 localTags599 = true := by decide +kernel

theorem localCovered599 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18039006315063 x) (upper : packedSubset x 35113767035447)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan599 localIndex599 localIndexSound599
    localCoverage599 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows599 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8

namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys600 : List Nat := []

private def localRows600 : List LiftReceipt := []

private theorem alignedRows600 :
    localRows600.map (fun row => row.record.core) = localKeys600 := by rfl

private def localPlan600 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch1[6]'(by decide), batch23[56]'(by decide), batch23[57]'(by decide), batch24[6]'(by decide), batch24[15]'(by decide)
]
  ears := #[]
  accepted := localKeys600.contains
  exactCore := true

private def localIndex600 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨18039006315023, 3, [2, 3, 8], 26⟩, ⟨18039006315039, 2, [0, 1, 2, 8, 9], 30⟩, ⟨18039006315055, 2, [1, 2, 3, 4, 8], 29⟩, ⟨18039006323215, 2, [1, 2, 6, 8, 9], 28⟩, ⟨18039006577167, 3, [4, 8, 9], 30⟩
]

private theorem localIndexSound600 : checkSeedIndex localPlan600 localIndex600 = true :=
  index_of_summary_map localPlan600 (by decide +kernel)

private def localTags600 : Array Nat :=
  #[
  1394158135632372355350455293189984193150980
]

private theorem localCoverage600 :
    indexedCliqueCoverage localPlan600 localIndex600 18039006315023 35113767035455 localTags600 = true := by decide +kernel

theorem localCovered600 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18039006315023 x) (upper : packedSubset x 35113767035455)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan600 localIndex600 localIndexSound600
    localCoverage600 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows600 kept (equal rfl ▸ correct) noClique

private def localKeys601 : List Nat := [18039006315303, 18039006839591, 18039039869735, 18043301282599, 18047629804327]

private def localRows601 : List LiftReceipt := [liftRows200[1]'(by decide), liftRows200[5]'(by decide), liftRows200[3]'(by decide), liftRows200[2]'(by decide), liftRows200[4]'(by decide)]

private theorem alignedRows601 :
    localRows601.map (fun row => row.record.core) = localKeys601 := by rfl

private def localPlan601 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch6[9]'(by decide), batch23[31]'(by decide), batch23[63]'(by decide), batch24[0]'(by decide), batch24[8]'(by decide), batch25[6]'(by decide),
  batch26[8]'(by decide), batch26[40]'(by decide), batch26[53]'(by decide), batch27[16]'(by decide), batch27[20]'(by decide), batch30[20]'(by decide),
  batch36[5]'(by decide), batch36[12]'(by decide), batch40[18]'(by decide), batch40[29]'(by decide), batch41[1]'(by decide), batch65[56]'(by decide),
  batch66[23]'(by decide), batch66[40]'(by decide), batch67[8]'(by decide), batch67[21]'(by decide), batch70[22]'(by decide), batch70[27]'(by decide),
  batch71[5]'(by decide), batch72[12]'(by decide), batch77[2]'(by decide), batch77[9]'(by decide), batch79[27]'(by decide), batch79[54]'(by decide),
  batch83[31]'(by decide), batch83[32]'(by decide), batch83[34]'(by decide), batch83[53]'(by decide), batch84[62]'(by decide), batch88[26]'(by decide),
  batch94[50]'(by decide), batch95[0]'(by decide), batch96[23]'(by decide), batch97[7]'(by decide), batch97[41]'(by decide), batch98[4]'(by decide),
  batch98[5]'(by decide), batch98[6]'(by decide)
]
  ears := #[]
  accepted := localKeys601.contains
  exactCore := true

private def localIndex601 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901567370007, 3, [0, 4, 6, 9], 33⟩, ⟨18038998188823, 2, [0, 2, 3, 5, 9], 27⟩, ⟨18039006315279, 3, [5, 6, 8], 35⟩, ⟨18039006315287, 3, [0, 3, 8, 9], 27⟩, ⟨18039006323239, 3, [0, 3, 4, 8], 31⟩, ⟨18039065559591, 3, [3, 4, 5, 6], 30⟩,
  ⟨18041145410343, 2, [0, 3, 4, 5, 9], 22⟩, ⟨18043360002599, 3, [0, 3, 6], 24⟩, ⟨17772710478375, 3, [5, 6, 7, 9], 25⟩, ⟨17781308277287, 3, [0, 3, 7, 9], 21⟩, ⟨17781333443111, 3, [5, 7, 8, 9], 25⟩, ⟨18588762128935, 3, [1, 3, 8], 21⟩,
  ⟨19963176829479, 3, [0, 1, 8, 9], 18⟩, ⟨20242316149287, 3, [1, 6, 7], 18⟩, ⟨26835099337255, 3, [0, 3, 8], 15⟩, ⟨26568802976295, 2, [0, 1, 6, 8, 9], 14⟩, ⟨31233137459751, 3, [0, 1, 7, 8], 17⟩, ⟨18039006315319, 3, [0, 3, 8, 9], 31⟩,
  ⟨17764128670503, 3, [3, 5, 7, 8], 35⟩, ⟨18039014703911, 3, [0, 2, 3, 6], 26⟩, ⟨18039040393767, 3, [0, 3, 5, 8], 35⟩, ⟨18039073424167, 3, [0, 3, 6, 8], 22⟩, ⟨17768423899687, 3, [0, 3, 5], 17⟩, ⟨18043326448423, 3, [0, 5, 8, 9], 25⟩,
  ⟨17772718342951, 3, [0, 3, 6], 15⟩, ⟨18060472763175, 3, [0, 3, 5, 7], 23⟩, ⟨19138510078759, 3, [0, 1, 3, 5], 27⟩, ⟨19138517943079, 3, [0, 1, 3, 5], 25⟩, ⟨20238029570855, 3, [0, 3, 8], 15⟩, ⟨19971733209895, 3, [3, 4, 6, 7], 21⟩,
  ⟨22162174919463, 3, [0, 3, 8], 15⟩, ⟨22162175443495, 3, [0, 5, 7, 8], 27⟩, ⟨22437077992231, 3, [0, 3, 5, 8], 24⟩, ⟨22441339404839, 3, [0, 5, 8, 9], 31⟩, ⟨24361189786407, 3, [0, 1, 7, 8], 21⟩, ⟨29034114204455, 3, [0, 1, 3, 8], 22⟩,
  ⟨18039014703911, 3, [0, 1, 3, 6], 30⟩, ⟨18039106978343, 3, [0, 3, 6, 8], 40⟩, ⟨17777013309991, 2, [0, 3, 5, 6, 9], 22⟩, ⟨20238021706279, 3, [0, 7, 8], 26⟩, ⟨22170764854055, 3, [0, 3, 8], 19⟩, ⟨26835099861543, 3, [0, 1, 8, 9], 17⟩,
  ⟨26835132891687, 3, [0, 3, 6, 8], 30⟩, ⟨26564508008999, 3, [0, 1, 5, 8], 22⟩
]

private theorem localIndexSound601 : checkSeedIndex localPlan601 localIndex601 = true :=
  index_of_summary_map localPlan601 (by decide +kernel)

private def localTags601 : Array Nat :=
  #[
  3065036388862362857052744223633632370145961114645823491, 393857384159249394507844597592633018581774509354831183905, 3927078284404074089317866018227017540952859482203553834, 3735507572653594814940500680729865529493890388942585898,
  395964534927035840670716698467577863056036428565258502184, 3735507572652208823695905105170594947244377398151417862, 3262552580151820716385080384223228486022045786662567976, 393282670653880622434235303598834297776914945450390847527,
  3735507572652208823695905100241729136405912255587553303, 393091105787912298721147430430595732511550573738518446120, 394719385223420095896566200780763369658260647740256157729, 392420630128584503001716560057285596994174974884248424456,
  17601045532672
]

private theorem localCoverage601 :
    indexedCliqueCoverage localPlan601 localIndex601 18039006315271 35113767035711 localTags601 = true := by decide +kernel

theorem localCovered601 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18039006315271 x) (upper : packedSubset x 35113767035711)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan601 localIndex601 localIndexSound601
    localCoverage601 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows601 kept (equal rfl ▸ correct) noClique

private def localKeys602 : List Nat := [18039006315159, 18039039869591]

private def localRows602 : List LiftReceipt := [liftRows200[6]'(by decide), liftRows200[7]'(by decide)]

private theorem alignedRows602 :
    localRows602.map (fun row => row.record.core) = localKeys602 := by rfl

private def localPlan602 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch1[0]'(by decide), batch1[50]'(by decide), batch2[60]'(by decide), batch6[24]'(by decide), batch7[25]'(by decide), batch7[49]'(by decide),
  batch16[34]'(by decide), batch18[16]'(by decide), batch23[61]'(by decide), batch23[62]'(by decide), batch24[0]'(by decide), batch24[7]'(by decide),
  batch24[8]'(by decide), batch24[16]'(by decide), batch25[7]'(by decide), batch28[17]'(by decide), batch31[2]'(by decide), batch34[4]'(by decide),
  batch40[17]'(by decide), batch60[41]'(by decide), batch62[42]'(by decide), batch65[18]'(by decide), batch65[55]'(by decide), batch71[4]'(by decide),
  batch81[62]'(by decide), batch83[30]'(by decide), batch94[37]'(by decide), batch94[50]'(by decide), batch94[61]'(by decide)
]
  ears := #[]
  accepted := localKeys602.contains
  exactCore := true

private def localIndex602 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨17901558981527, 2, [0, 3, 4, 5, 6], 28⟩, ⟨17901559235479, 3, [0, 3, 5, 9], 35⟩, ⟨17901567623831, 3, [3, 4, 5, 9], 29⟩, ⟨17901576274583, 2, [0, 1, 3, 5, 6], 25⟩, ⟨17901584138903, 3, [0, 1, 3, 6], 26⟩,
  ⟨17903714845335, 2, [0, 3, 4, 5, 9], 22⟩, ⟨17905862328983, 3, [0, 3, 5, 9], 35⟩, ⟨18039006315151, 3, [5, 6, 8], 35⟩, ⟨18039006315175, 3, [0, 3, 8, 9], 27⟩, ⟨18039006315287, 3, [0, 3, 8, 9], 27⟩, ⟨18039006323223, 3, [0, 3, 4, 8], 39⟩,
  ⟨18039006323239, 3, [0, 3, 4, 8], 31⟩, ⟨18039006839319, 3, [0, 5, 6, 9], 25⟩, ⟨18039073423895, 3, [0, 6, 8, 9], 25⟩, ⟨18451323175575, 3, [0, 8, 9], 26⟩, ⟨19001078989463, 3, [0, 3, 5, 8], 24⟩, ⟨20100590617239, 3, [0, 6, 8, 9], 20⟩,
  ⟨26835099337239, 3, [0, 8, 9], 19⟩, ⟨17910190850711, 3, [0, 3, 6, 9], 32⟩, ⟨17918747230871, 3, [0, 7, 8, 9], 29⟩, ⟨18038998188711, 2, [0, 1, 3, 5, 9], 28⟩, ⟨18039006315191, 3, [0, 3, 8, 9], 31⟩, ⟨18047596249751, 3, [0, 3, 8, 9], 36⟩,
  ⟨22299647427223, 3, [0, 3, 5, 8], 32⟩, ⟨22162174919319, 3, [0, 3, 8], 15⟩, ⟨18039006839575, 3, [0, 5, 6, 9], 29⟩, ⟨18039014703911, 3, [0, 1, 3, 6], 30⟩, ⟨18039040393751, 3, [0, 5, 8, 9], 31⟩
]

private theorem localIndexSound602 : checkSeedIndex localPlan602 localIndex602 = true :=
  index_of_summary_map localPlan602 (by decide +kernel)

private def localTags602 : Array Nat :=
  #[
  1245160026074583591313541377474708726485978549944778760, 3927078284404074068174510350563953649944489787382759442, 394527836434081279743646702731390593710631891663881699370, 4022860717232131899340382847367440085295868270875119623,
  393665787231142889687349864170423606544222234562421260331, 383128361245043806180087124494560388179688132307324933, 484908797060316605288735196988690329998394491598143493, 1396540216046597636548852084163134729879565
]

private theorem localCoverage602 :
    indexedCliqueCoverage localPlan602 localIndex602 18039006315143 35113767035839 localTags602 = true := by decide +kernel

theorem localCovered602 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18039006315143 x) (upper : packedSubset x 35113767035839)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan602 localIndex602 localIndexSound602
    localCoverage602 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows602 kept (equal rfl ▸ correct) noClique

private def localKeys603 : List Nat := []

private def localRows603 : List LiftReceipt := []

private theorem alignedRows603 :
    localRows603.map (fun row => row.record.core) = localKeys603 := by rfl

private def localPlan603 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch22[36]'(by decide), batch23[58]'(by decide), batch23[59]'(by decide), batch23[60]'(by decide)
]
  ears := #[]
  accepted := localKeys603.contains
  exactCore := true

private def localIndex603 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨18038997926735, 3, [1, 2, 8, 9], 35⟩, ⟨18039006315087, 2, [1, 2, 6, 8, 9], 31⟩, ⟨18039006315095, 3, [0, 3, 8, 9], 39⟩, ⟨18039006315111, 3, [0, 3, 8, 9], 39⟩
]

private theorem localIndexSound603 : checkSeedIndex localPlan603 localIndex603 = true :=
  index_of_summary_map localPlan603 (by decide +kernel)

private def localTags603 : Array Nat :=
  #[
  478910702595435985579880497602699356772416755465715719, 392420628758092218055334898761653696294391250598725091374, 71
]

private theorem localCoverage603 :
    indexedCliqueCoverage localPlan603 localIndex603 18039006315079 35113767035903 localTags603 = true := by decide +kernel

theorem localCovered603 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18039006315079 x) (upper : packedSubset x 35113767035903)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan603 localIndex603 localIndexSound603
    localCoverage603 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows603 kept (equal rfl ▸ correct) noClique

private def localKeys604 : List Nat := [18039006319143, 18039006581287, 18039039873575, 18039040135719, 18041153802791, 18041154064935, 18041187357223, 18041187619367, 18047596253735, 18047596515879, 18047629808167, 18047630070311, 18049743737383, 18049743999527, 18049777291815, 18049777553959, 19138517946919, 19138518209063, 19138551501351, 19138551763495, 19140665430567, 19140665692711, 19140698984999, 19140699247143, 19147107881511, 19147108143655, 19147141435943, 19147141698087, 19149255365159, 19149255627303, 19149288919591, 19149289181735, 22437052830247, 22437053092391, 22437086384679, 22437086646823, 22439200313895, 22439200576039, 22439233868327, 22439234130471, 22445642764839, 22445643026983, 22445676319271, 22445676581415, 22447790248487, 22447790510631, 22447823802919, 22447824065063, 23536564458023, 23536564720167, 23536598012455, 23536598274599, 23538711941671, 23538712203815, 23538745496103, 23538745758247, 23545154392615, 23545154654759, 23545187947047, 23545188209191, 23547301876263, 23547302138407, 23547335430695, 23547335692839]

private def localRows604 : List LiftReceipt := [liftRows200[8]'(by decide), liftRows201[8]'(by decide), liftRows200[24]'(by decide), liftRows201[24]'(by decide), liftRows200[16]'(by decide), liftRows201[16]'(by decide), liftRows201[0]'(by decide), liftRows202[0]'(by decide), liftRows200[12]'(by decide), liftRows201[12]'(by decide), liftRows200[28]'(by decide), liftRows201[28]'(by decide), liftRows200[20]'(by decide), liftRows201[20]'(by decide), liftRows201[4]'(by decide), liftRows202[4]'(by decide), liftRows200[10]'(by decide), liftRows201[10]'(by decide), liftRows200[26]'(by decide), liftRows201[26]'(by decide), liftRows200[18]'(by decide), liftRows201[18]'(by decide), liftRows201[2]'(by decide), liftRows202[2]'(by decide), liftRows200[14]'(by decide), liftRows201[14]'(by decide), liftRows200[30]'(by decide), liftRows201[30]'(by decide), liftRows200[22]'(by decide), liftRows201[22]'(by decide), liftRows201[6]'(by decide), liftRows202[6]'(by decide), liftRows200[9]'(by decide), liftRows201[9]'(by decide), liftRows200[25]'(by decide), liftRows201[25]'(by decide), liftRows200[17]'(by decide), liftRows201[17]'(by decide), liftRows201[1]'(by decide), liftRows202[1]'(by decide), liftRows200[13]'(by decide), liftRows201[13]'(by decide), liftRows200[29]'(by decide), liftRows201[29]'(by decide), liftRows200[21]'(by decide), liftRows201[21]'(by decide), liftRows201[5]'(by decide), liftRows202[5]'(by decide), liftRows200[11]'(by decide), liftRows201[11]'(by decide), liftRows200[27]'(by decide), liftRows201[27]'(by decide), liftRows200[19]'(by decide), liftRows201[19]'(by decide), liftRows201[3]'(by decide), liftRows202[3]'(by decide), liftRows200[15]'(by decide), liftRows201[15]'(by decide), liftRows200[31]'(by decide), liftRows201[31]'(by decide), liftRows200[23]'(by decide), liftRows201[23]'(by decide), liftRows201[7]'(by decide), liftRows202[7]'(by decide)]

private theorem alignedRows604 :
    localRows604.map (fun row => row.record.core) = localKeys604 := by rfl

private def localPlan604 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch24[8]'(by decide), batch24[26]'(by decide), batch25[5]'(by decide), batch26[32]'(by decide), batch27[16]'(by decide), batch27[20]'(by decide),
  batch30[20]'(by decide), batch36[1]'(by decide), batch36[5]'(by decide), batch36[10]'(by decide), batch40[18]'(by decide), batch40[25]'(by decide),
  batch40[29]'(by decide), batch41[1]'(by decide), batch66[28]'(by decide), batch67[22]'(by decide), batch70[20]'(by decide), batch70[31]'(by decide),
  batch72[4]'(by decide), batch72[25]'(by decide), batch74[40]'(by decide), batch79[29]'(by decide), batch79[61]'(by decide), batch87[10]'(by decide),
  batch88[5]'(by decide), batch94[48]'(by decide), batch96[48]'(by decide), batch97[21]'(by decide), batch97[47]'(by decide), batch98[3]'(by decide)
]
  ears := #[]
  accepted := localKeys604.contains
  exactCore := true

private def localIndex604 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨18039006323239, 3, [0, 3, 4, 8], 31⟩, ⟨18039014707751, 3, [0, 6, 8], 26⟩, ⟨17764187390503, 2, [0, 2, 4, 5, 6], 23⟩, ⟨18043293155879, 3, [0, 7, 8, 9], 35⟩, ⟨17781308277287, 3, [0, 3, 7, 9], 21⟩, ⟨17781333443111, 3, [5, 7, 8, 9], 25⟩,
  ⟨18588762128935, 3, [1, 3, 8], 21⟩, ⟨20238021444135, 3, [1, 4, 8], 21⟩, ⟨19963176829479, 3, [0, 1, 8, 9], 18⟩, ⟨20240168665639, 3, [0, 4, 9], 19⟩, ⟨26835099337255, 3, [0, 3, 8], 15⟩, ⟨26562360525351, 3, [0, 4, 8], 17⟩,
  ⟨26568802976295, 2, [0, 1, 6, 8, 9], 14⟩, ⟨31233137459751, 3, [0, 1, 7, 8], 17⟩, ⟨17764128936487, 3, [0, 3, 4, 5], 31⟩, ⟨18039073428007, 3, [0, 3, 6, 8], 26⟩, ⟨17768423379495, 3, [0, 3, 9], 23⟩, ⟨17768456929831, 3, [0, 3, 5, 6], 41⟩,
  ⟨17783447376423, 3, [0, 4, 7, 9], 31⟩, ⟨17789890085415, 3, [0, 2, 5, 7], 25⟩, ⟨18316023321127, 2, [0, 1, 4, 6, 9], 19⟩, ⟨20238029574695, 3, [0, 3, 4, 8], 16⟩, ⟨19971741598247, 3, [0, 3, 4, 6], 26⟩, ⟨26560246600231, 3, [0, 3, 6, 8], 20⟩,
  ⟨27659724673575, 3, [0, 3, 8], 26⟩, ⟨18039014707751, 3, [0, 4, 6, 8], 41⟩, ⟨18322466030119, 3, [0, 4, 7], 22⟩, ⟨21062663295527, 3, [0, 3, 4, 8], 28⟩, ⟨24361198178855, 3, [0, 3, 4, 8], 25⟩, ⟨26835099341351, 3, [0, 3, 8], 19⟩
]

private theorem localIndexSound604 : checkSeedIndex localPlan604 localIndex604 = true :=
  index_of_summary_map localPlan604 (by decide +kernel)

private def localTags604 : Array Nat :=
  #[
  3256601254607680139049144342970379946981235082671292421, 394330320333756572778511903826864056518842977946670989351, 392707977518547721992128375935291568195368457437968928796, 394432043680132449946970222956746426961885687312867065890,
  393857346250725551408549376855252425139341985822582374441, 4501768587453130274112913769646207635037192060351348768, 392899543845592585629541451994171023332372741643922116619, 393468298808854248519404557242597401177308825730137853956,
  394048911116693870676916909547387439566461629380484993033, 4118643150060188369397556847851211903877053527530344464, 4124601692369391952648935222673155191275105429357002799, 4501768496800599000376152045404252464982640927633244207,
  4501768587475431019311444392787818580277494745479712780, 4022860717232131899340382847367515367605443575292497932, 394521889493198163861673555257482974776485790220802785323, 4118643150060188369397556852769197217469558191844950059,
  4124585615851381312716834982156920255189749948834644015, 2394559359067360023428246956498028889125890346273472559, 395096575321022872183557613325251302651972307392678264858, 394617670464503669586844087485160158090036426995655442475,
  4124585615851381312716834977226845702996014500202024967, 392995329110570679142259272618793012102243136836538728495, 4501768496800599000376152045404177440928889892594978822, 4501768587743039961693811870486246922852899052512284683,
  393468298808852865271551869608904099145526113936098136088, 393468298808854248859686924163535864641827083468504236075, 3831295851486814617343983044943417700245123228367065095, 4118643150061570957838928833628637654791541756122497065,
  3927078284404074089297096434627886938661010802487001135, 4501768496800599021472776561040168858507670126515126314, 3735507572652208844818491580476697883671889530145411084, 4022860807841447993094842756741452017196417290483597352,
  3831295851488198907218280414894839478230155711300436011, 4118643150061570957781813568184754347963521485696008233, 393665814999562489804020748070153074319244490100496400431, 4096
]

private theorem localCoverage604 :
    indexedCliqueCoverage localPlan604 localIndex604 18039006319111 35113767039527 localTags604 = true := by decide +kernel

theorem localCovered604 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18039006319111 x) (upper : packedSubset x 35113767039527)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan604 localIndex604 localIndexSound604
    localCoverage604 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows604 kept (equal rfl ▸ correct) noClique

private def localKeys605 : List Nat := [18039006319127, 18039006581271, 18039039873559, 18039040135703, 18041153802775, 18041154064919, 18041187357207, 18041187619351, 18047596253719, 18047596515863, 18047629808151, 18047630070295, 18049743737367, 18049743999511, 18049777291799, 18049777553943, 19138517946903, 19138518209047, 19138551501335, 19138551763479, 19140665430551, 19140665692695, 19140698984983, 19140699247127, 19147107881495, 19147108143639, 19147141435927, 19147141698071, 19149255365143, 19149255627287, 19149288919575, 19149289181719, 22437052830231, 22437053092375, 22437086384663, 22437086646807, 22439200313879, 22439200576023, 22439233868311, 22439234130455, 22445642764823, 22445643026967, 22445676319255, 22445676581399, 22447790248471, 22447790510615, 22447823802903, 22447824065047, 23536564458007, 23536564720151, 23536598012439, 23536598274583, 23538711941655, 23538712203799, 23538745496087, 23538745758231, 23545154392599, 23545154654743, 23545187947031, 23545188209175, 23547301876247, 23547302138391, 23547335430679, 23547335692823]

private def localRows605 : List LiftReceipt := [liftRows202[8]'(by decide), liftRows203[8]'(by decide), liftRows202[24]'(by decide), liftRows203[24]'(by decide), liftRows202[16]'(by decide), liftRows203[16]'(by decide), liftRows203[0]'(by decide), liftRows204[0]'(by decide), liftRows202[12]'(by decide), liftRows203[12]'(by decide), liftRows202[28]'(by decide), liftRows203[28]'(by decide), liftRows202[20]'(by decide), liftRows203[20]'(by decide), liftRows203[4]'(by decide), liftRows204[4]'(by decide), liftRows202[10]'(by decide), liftRows203[10]'(by decide), liftRows202[26]'(by decide), liftRows203[26]'(by decide), liftRows202[18]'(by decide), liftRows203[18]'(by decide), liftRows203[2]'(by decide), liftRows204[2]'(by decide), liftRows202[14]'(by decide), liftRows203[14]'(by decide), liftRows202[30]'(by decide), liftRows203[30]'(by decide), liftRows202[22]'(by decide), liftRows203[22]'(by decide), liftRows203[6]'(by decide), liftRows204[6]'(by decide), liftRows202[9]'(by decide), liftRows203[9]'(by decide), liftRows202[25]'(by decide), liftRows203[25]'(by decide), liftRows202[17]'(by decide), liftRows203[17]'(by decide), liftRows203[1]'(by decide), liftRows204[1]'(by decide), liftRows202[13]'(by decide), liftRows203[13]'(by decide), liftRows202[29]'(by decide), liftRows203[29]'(by decide), liftRows202[21]'(by decide), liftRows203[21]'(by decide), liftRows203[5]'(by decide), liftRows204[5]'(by decide), liftRows202[11]'(by decide), liftRows203[11]'(by decide), liftRows202[27]'(by decide), liftRows203[27]'(by decide), liftRows202[19]'(by decide), liftRows203[19]'(by decide), liftRows203[3]'(by decide), liftRows204[3]'(by decide), liftRows202[15]'(by decide), liftRows203[15]'(by decide), liftRows202[31]'(by decide), liftRows203[31]'(by decide), liftRows202[23]'(by decide), liftRows203[23]'(by decide), liftRows203[7]'(by decide), liftRows204[7]'(by decide)]

private theorem alignedRows605 :
    localRows605.map (fun row => row.record.core) = localKeys605 := by rfl

private def localPlan605 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[34]'(by decide), batch1[0]'(by decide), batch1[31]'(by decide), batch1[33]'(by decide), batch3[54]'(by decide), batch6[30]'(by decide),
  batch10[2]'(by decide), batch17[60]'(by decide), batch18[17]'(by decide), batch21[45]'(by decide), batch22[57]'(by decide), batch24[25]'(by decide),
  batch24[62]'(by decide), batch27[8]'(by decide), batch27[63]'(by decide), batch28[19]'(by decide), batch28[39]'(by decide), batch29[24]'(by decide),
  batch33[52]'(by decide), batch34[24]'(by decide), batch35[5]'(by decide), batch36[27]'(by decide), batch39[35]'(by decide), batch40[17]'(by decide),
  batch62[38]'(by decide), batch78[52]'(by decide), batch94[56]'(by decide), batch98[18]'(by decide)
]
  ears := #[]
  accepted := localKeys605.contains
  exactCore := true

private def localIndex605 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨26699799478807, 3, [0, 4, 8], 17⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17901559763479, 2, [0, 3, 4, 5, 9], 26⟩, ⟨17901567889943, 3, [0, 3, 5, 9], 33⟩,
  ⟨17901659640343, 3, [0, 6, 8, 9], 30⟩, ⟨17905854206487, 2, [0, 4, 5, 7, 9], 21⟩, ⟨17905862332951, 3, [0, 5, 9], 25⟩, ⟨17918739108375, 3, [0, 4, 7, 9], 31⟩, ⟨18038997938711, 3, [0, 3, 4, 6], 33⟩, ⟨18039014707735, 3, [0, 6, 8], 26⟩,
  ⟨18039065039383, 3, [0, 3, 4, 6], 30⟩, ⟨18056177799703, 3, [0, 3, 6, 7], 21⟩, ⟨18451315053079, 2, [0, 1, 4, 5, 6], 18⟩, ⟨18451323179543, 3, [4, 8, 9], 20⟩, ⟨18451348345367, 2, [0, 4, 6, 8, 9], 18⟩, ⟨18453462274583, 3, [0, 4, 9], 28⟩,
  ⟨20100582494743, 2, [0, 1, 4, 8, 9], 16⟩, ⟨20100615782935, 3, [0, 2, 8, 9], 18⟩, ⟨20102729716247, 3, [0, 4, 6], 24⟩, ⟨21200102244887, 3, [6, 8, 9], 27⟩, ⟨26697685553687, 3, [6, 8, 9], 16⟩, ⟨26835099337239, 3, [0, 8, 9], 19⟩,
  ⟨17918747234839, 3, [0, 7, 8, 9], 31⟩, ⟨20100590621207, 3, [4, 6, 8, 9], 31⟩, ⟨17764137062919, 2, [0, 2, 3, 4, 6], 27⟩, ⟨27797163627031, 3, [0, 6, 8], 24⟩
]

private theorem localIndexSound605 : checkSeedIndex localPlan605 localIndex605 = true :=
  index_of_summary_map localPlan605 (by decide +kernel)

private def localTags605 : Array Nat :=
  #[
  3831295851486814617343983044943342565509482891107762189, 4118643150061577082921533410520979995534475527950303273, 3927078284404074089338635522566553149542897923462201391, 4501768496800599021566237191440333127439647443755139114,
  3735507572652208844844453698581374210165365596364673027, 4022860808131350534746035517848296181662182710260072488, 3831295851488201629451255328075985732520751309677068331, 4118643150061575381405852868657965738709202894624260137,
  2969248201083088082335402985364084305565355596839059503, 4501768587698438471296750624203100536036324036917133344, 393761590125326995338004510968757479296453921032362987543, 392606270067117183314319051672317644554526425519763886081,
  392420649219517933266200514956289976000676268712498106393, 4124571000835008003687652940378518540165800472977870856, 394240497814042224479664645084329681296960414104027594799, 4501768587274724312524668784513921888856005168569847824,
  393857369634683461156778375406875576253407353470568370179, 3160818821779622307883271846162133201345695100055326721, 394048935871433988372369851705935892649008054207200559138, 3262552580218719889496161895563850745441727771100971049,
  3933032532615590096420617278949117913848378757845876775, 3070987714495704033247770858565458396505101792178798634, 394521889493199544046984618535317067570675241990725173281, 393186894066880707603625598611864305788986095096065232914,
  394048906641401241754207641695068541770777051161965297698, 392995324816675080180649444300556158082976829380642865193, 4501768496800599000376152045404177440928872420400041984, 4501768587720739216495281247344711407492746651951108119,
  392606270067115802788725299406132050229735788139626237975, 392606270067117183314319051672317644555673172012451168299, 4118643150060188369397556847851211905023237117507932178, 4124601692369391952648935222685244633938692458199580719,
  4501768496800599000376152045404252409644660467663831087, 4501768587274724312524668784513997042034149922297286659, 1397220687321076761493535998386540297457667
]

private theorem localCoverage605 :
    indexedCliqueCoverage localPlan605 localIndex605 18039006319127 35113767039511 localTags605 = true := by decide +kernel

theorem localCovered605 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18039006319127 x) (upper : packedSubset x 35113767039511)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan605 localIndex605 localIndexSound605
    localCoverage605 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows605 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8

namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys606 : List Nat := [18039006319159, 18039006581303, 18039039873591, 18039040135735, 18041153802807, 18041154064951, 18041187357239, 18041187619383, 18047596253751, 18047596515895, 18047629808183, 18047630070327, 18049743737399, 18049743999543, 18049777291831, 18049777553975, 19138517946935, 19138518209079, 19138551501367, 19138551763511, 19140665430583, 19140665692727, 19140698985015, 19140699247159, 19147107881527, 19147108143671, 19147141435959, 19147141698103, 19149255365175, 19149255627319, 19149288919607, 19149289181751, 22437052830263, 22437053092407, 22437086384695, 22437086646839, 22439200313911, 22439200576055, 22439233868343, 22439234130487, 22445642764855, 22445643026999, 22445676319287, 22445676581431, 22447790248503, 22447790510647, 22447823802935, 22447824065079, 23536564458039, 23536564720183, 23536598012471, 23536598274615, 23538711941687, 23538712203831, 23538745496119, 23538745758263, 23545154392631, 23545154654775, 23545187947063, 23545188209207, 23547301876279, 23547302138423, 23547335430711, 23547335692855]

private def localRows606 : List LiftReceipt := [liftRows204[8]'(by decide), liftRows205[8]'(by decide), liftRows204[24]'(by decide), liftRows205[24]'(by decide), liftRows204[16]'(by decide), liftRows205[16]'(by decide), liftRows205[0]'(by decide), liftRows206[0]'(by decide), liftRows204[12]'(by decide), liftRows205[12]'(by decide), liftRows204[28]'(by decide), liftRows205[28]'(by decide), liftRows204[20]'(by decide), liftRows205[20]'(by decide), liftRows205[4]'(by decide), liftRows206[4]'(by decide), liftRows204[10]'(by decide), liftRows205[10]'(by decide), liftRows204[26]'(by decide), liftRows205[26]'(by decide), liftRows204[18]'(by decide), liftRows205[18]'(by decide), liftRows205[2]'(by decide), liftRows206[2]'(by decide), liftRows204[14]'(by decide), liftRows205[14]'(by decide), liftRows204[30]'(by decide), liftRows205[30]'(by decide), liftRows204[22]'(by decide), liftRows205[22]'(by decide), liftRows205[6]'(by decide), liftRows206[6]'(by decide), liftRows204[9]'(by decide), liftRows205[9]'(by decide), liftRows204[25]'(by decide), liftRows205[25]'(by decide), liftRows204[17]'(by decide), liftRows205[17]'(by decide), liftRows205[1]'(by decide), liftRows206[1]'(by decide), liftRows204[13]'(by decide), liftRows205[13]'(by decide), liftRows204[29]'(by decide), liftRows205[29]'(by decide), liftRows204[21]'(by decide), liftRows205[21]'(by decide), liftRows205[5]'(by decide), liftRows206[5]'(by decide), liftRows204[11]'(by decide), liftRows205[11]'(by decide), liftRows204[27]'(by decide), liftRows205[27]'(by decide), liftRows204[19]'(by decide), liftRows205[19]'(by decide), liftRows205[3]'(by decide), liftRows206[3]'(by decide), liftRows204[15]'(by decide), liftRows205[15]'(by decide), liftRows204[31]'(by decide), liftRows205[31]'(by decide), liftRows204[23]'(by decide), liftRows205[23]'(by decide), liftRows205[7]'(by decide), liftRows206[7]'(by decide)]

private theorem alignedRows606 :
    localRows606.map (fun row => row.record.core) = localKeys606 := by rfl

private def localPlan606 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[34]'(by decide), batch1[0]'(by decide), batch1[31]'(by decide), batch1[33]'(by decide), batch3[28]'(by decide), batch10[2]'(by decide),
  batch17[56]'(by decide), batch18[17]'(by decide), batch21[45]'(by decide), batch22[57]'(by decide), batch24[62]'(by decide), batch27[8]'(by decide),
  batch27[34]'(by decide), batch27[63]'(by decide), batch28[39]'(by decide), batch29[24]'(by decide), batch33[52]'(by decide), batch35[5]'(by decide),
  batch35[31]'(by decide), batch36[27]'(by decide), batch38[61]'(by decide), batch62[38]'(by decide), batch78[52]'(by decide), batch94[48]'(by decide)
]
  ears := #[]
  accepted := localKeys606.contains
  exactCore := true

private def localIndex606 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨26699799478807, 3, [0, 4, 8], 17⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17901559501367, 2, [0, 3, 4, 5, 9], 26⟩, ⟨17901659640343, 3, [0, 6, 8, 9], 30⟩,
  ⟨17905854202423, 3, [0, 5, 7, 9], 39⟩, ⟨17905862332951, 3, [0, 5, 9], 25⟩, ⟨17918739108375, 3, [0, 4, 7, 9], 31⟩, ⟨18038997938711, 3, [0, 3, 4, 6], 33⟩, ⟨18039065039383, 3, [0, 3, 4, 6], 30⟩, ⟨18056177799703, 3, [0, 3, 6, 7], 21⟩,
  ⟨18451314790967, 3, [1, 4, 9], 21⟩, ⟨18451315053079, 2, [0, 1, 4, 5, 6], 18⟩, ⟨18451348345367, 2, [0, 4, 6, 8, 9], 18⟩, ⟨18453462274583, 3, [0, 4, 9], 28⟩, ⟨20100582494743, 2, [0, 1, 4, 8, 9], 16⟩, ⟨20102729716247, 3, [0, 4, 6], 24⟩,
  ⟨20109172163127, 3, [4, 6, 7], 19⟩, ⟨21200102244887, 3, [6, 8, 9], 27⟩, ⟨26697651999287, 3, [0, 8, 9], 24⟩, ⟨17918747234839, 3, [0, 7, 8, 9], 31⟩, ⟨20100590621207, 3, [4, 6, 8, 9], 31⟩, ⟨18039014707751, 3, [0, 4, 6, 8], 41⟩
]

private theorem localIndexSound606 : checkSeedIndex localPlan606 localIndex606 = true :=
  index_of_summary_map localPlan606 (by decide +kernel)

private def localTags606 : Array Nat :=
  #[
  3831295851486814617343983044943342565509482891107762189, 4118643150061576062058855757129985067184829522529353769, 3927078284404074089328250691162578044513362670693646383, 4501768496800599021529891113430589334039933969450598442,
  3735507572652208844839262035544512682299203813443833859, 4022860808064454424233048225316031367587171397569937448, 3831295851488204351694613567319974636380162683988541483, 4118643150061574360558752105842575367032124673029177385,
  2969248201038486251640397769106993116772340878459207727, 4501768587653836980899689377920029099491027313905172512, 393474244288344464279660892386688036194348410269938880532, 392606270067117183314319051672317644554526425519763886081,
  392420646296470057113997617302637239131564932677621059606, 4124597307864479959940180606705507433260154279763644423, 393953150515624958325998123515108895693297250048947781679, 4501768587274724312524668784513921888856005168569847822,
  393665803307570313056774827417427289456605952112497594371, 3160818821779622307883271846162133182902328721771270145, 393857369544320840272350726825912001369321061360142319650, 3262551118672480387615871713143415127638372818503729193,
  3933029609612315434614780871579452481282339445980790823, 3070986252971765616853570517083556843317765350313623594, 394234546579287196011125033044618726939489662177143554081, 393091111634030349707831121709880490144598941339155501072,
  393857344698793005646912848316674753122824708771692347426, 392899542383847023370335864942655968397695775304531443753, 4501768496800599000376152045404177440928872420400041984, 4501768587653836980899689377920104215780468995083931668,
  392606270067115802788725299406132050229735788135331139604, 392606270067117183314319051672317644555672609062497746987, 4118643150060188369397556847851211905022955642531155984, 4124597307864479959940180611628328578110172010923687983,
  4501768496800599000376152045404252409644378984096727087, 4501768587274724312524668784513997005140661774878183427, 1396880404953918138542511384022249892745219
]

private theorem localCoverage606 :
    indexedCliqueCoverage localPlan606 localIndex606 18039006319159 35113767039543 localTags606 = true := by decide +kernel

theorem localCovered606 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18039006319159 x) (upper : packedSubset x 35113767039543)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan606 localIndex606 localIndexSound606
    localCoverage606 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows606 kept (equal rfl ▸ correct) noClique

private def localKeys607 : List Nat := []

private def localRows607 : List LiftReceipt := []

private theorem alignedRows607 :
    localRows607.map (fun row => row.record.core) = localKeys607 := by rfl

private def localPlan607 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch24[5]'(by decide)
]
  ears := #[]
  accepted := localKeys607.contains
  exactCore := true

private def localIndex607 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨18039006319119, 3, [6, 8, 9], 32⟩
]

private theorem localIndexSound607 : checkSeedIndex localPlan607 localIndex607 = true :=
  index_of_summary_map localPlan607 (by decide +kernel)

private def localTags607 : Array Nat :=
  #[
  4096
]

private theorem localCoverage607 :
    indexedCliqueCoverage localPlan607 localIndex607 18039006319119 35113767039551 localTags607 = true := by decide +kernel

theorem localCovered607 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18039006319119 x) (upper : packedSubset x 35113767039551)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan607 localIndex607 localIndexSound607
    localCoverage607 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows607 kept (equal rfl ▸ correct) noClique

private def localKeys608 : List Nat := [18039006319399, 18039039873831, 18047596253991, 18047629808423, 22437052830503]

private def localRows608 : List LiftReceipt := [liftRows206[8]'(by decide), liftRows206[11]'(by decide), liftRows206[10]'(by decide), liftRows206[12]'(by decide), liftRows206[9]'(by decide)]

private theorem alignedRows608 :
    localRows608.map (fun row => row.record.core) = localKeys608 := by rfl

private def localPlan608 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch22[48]'(by decide), batch24[8]'(by decide), batch26[8]'(by decide), batch27[16]'(by decide), batch27[20]'(by decide), batch30[20]'(by decide),
  batch40[29]'(by decide), batch41[1]'(by decide), batch65[62]'(by decide), batch66[23]'(by decide), batch66[28]'(by decide), batch67[22]'(by decide),
  batch70[5]'(by decide), batch73[44]'(by decide), batch77[9]'(by decide), batch79[54]'(by decide), batch83[34]'(by decide), batch87[10]'(by decide),
  batch94[48]'(by decide), batch97[9]'(by decide), batch97[41]'(by decide), batch98[3]'(by decide), batch98[60]'(by decide)
]
  ears := #[]
  accepted := localKeys608.contains
  exactCore := true

private def localIndex608 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨18038997930767, 3, [2, 4, 8], 33⟩, ⟨18039006323239, 3, [0, 3, 4, 8], 31⟩, ⟨18041145410343, 2, [0, 3, 4, 5, 9], 22⟩, ⟨17781308277287, 3, [0, 3, 7, 9], 21⟩, ⟨17781333443111, 3, [5, 7, 8, 9], 25⟩, ⟨18588762128935, 3, [1, 3, 8], 21⟩,
  ⟨26568802976295, 2, [0, 1, 6, 8, 9], 14⟩, ⟨31233137459751, 3, [0, 1, 7, 8], 17⟩, ⟨18039006319383, 3, [0, 3, 8, 9], 45⟩, ⟨17764128670503, 3, [3, 5, 7, 8], 35⟩, ⟨17764128936487, 3, [0, 3, 4, 5], 31⟩, ⟨18039073428007, 3, [0, 3, 6, 8], 26⟩,
  ⟨18043292898087, 3, [0, 3, 5, 9], 25⟩, ⟨18313875837735, 2, [0, 1, 3, 5, 6], 19⟩, ⟨19138517943079, 3, [0, 1, 3, 5], 25⟩, ⟨19971733209895, 3, [3, 4, 6, 7], 21⟩, ⟨22437077992231, 3, [0, 3, 5, 8], 24⟩, ⟨26560246600231, 3, [0, 3, 6, 8], 20⟩,
  ⟨18039014707751, 3, [0, 4, 6, 8], 41⟩, ⟨20238029574951, 3, [0, 3, 4], 23⟩, ⟨22170764854055, 3, [0, 3, 8], 19⟩, ⟨26835099341351, 3, [0, 3, 8], 19⟩, ⟨18056186184231, 2, [0, 3, 7, 8, 9], 22⟩
]

private theorem localIndexSound608 : checkSeedIndex localPlan608 localIndex608 = true :=
  index_of_summary_map localPlan608 (by decide +kernel)

private def localTags608 : Array Nat :=
  #[
  3065036388862362857052744223633632370145961114645823491, 392989393952333661653991243005997564191174044072137588769, 392893612981028156949667489473722733201664864636334116883, 3160818821779622329078550403178680683915716346921291796,
  392803770181686533773369853370436697429410643260238921762, 393665800384858327927568201354367869133986195639258714116, 5986402230159831294618670916550700277878045934882829
]

private theorem localCoverage608 :
    indexedCliqueCoverage localPlan608 localIndex608 18039006319367 35113767039807 localTags608 = true := by decide +kernel

theorem localCovered608 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18039006319367 x) (upper : packedSubset x 35113767039807)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan608 localIndex608 localIndexSound608
    localCoverage608 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows608 kept (equal rfl ▸ correct) noClique

private def localKeys609 : List Nat := []

private def localRows609 : List LiftReceipt := []

private theorem alignedRows609 :
    localRows609.map (fun row => row.record.core) = localKeys609 := by rfl

private def localPlan609 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch22[47]'(by decide), batch65[60]'(by decide), batch65[61]'(by decide)
]
  ears := #[]
  accepted := localKeys609.contains
  exactCore := true

private def localIndex609 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨18038997930639, 3, [2, 4, 9], 33⟩, ⟨18039006319255, 3, [0, 3, 8, 9], 36⟩, ⟨18039006319271, 3, [0, 3, 8, 9], 43⟩
]

private theorem localIndexSound609 : checkSeedIndex localPlan609 localIndex609 = true :=
  index_of_summary_map localPlan609 (by decide +kernel)

private def localTags609 : Array Nat :=
  #[
  4405931987586821145204034512157489512317807851968069640, 17592454549506
]

private theorem localCoverage609 :
    indexedCliqueCoverage localPlan609 localIndex609 18039006319239 35113767039935 localTags609 = true := by decide +kernel

theorem localCovered609 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18039006319239 x) (upper : packedSubset x 35113767039935)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan609 localIndex609 localIndexSound609
    localCoverage609 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows609 kept (equal rfl ▸ correct) noClique

private def localKeys610 : List Nat := []

private def localRows610 : List LiftReceipt := []

private theorem alignedRows610 :
    localRows610.map (fun row => row.record.core) = localKeys610 := by rfl

private def localPlan610 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch22[36]'(by decide), batch22[47]'(by decide), batch23[58]'(by decide), batch23[59]'(by decide), batch23[60]'(by decide)
]
  ears := #[]
  accepted := localKeys610.contains
  exactCore := true

private def localIndex610 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨18038997926735, 3, [1, 2, 8, 9], 35⟩, ⟨18038997930639, 3, [2, 4, 9], 33⟩, ⟨18039006315087, 2, [1, 2, 6, 8, 9], 31⟩, ⟨18039006315095, 3, [0, 3, 8, 9], 39⟩, ⟨18039006315111, 3, [0, 3, 8, 9], 39⟩
]

private theorem localIndexSound610 : checkSeedIndex localPlan610 localIndex610 = true :=
  index_of_summary_map localPlan610 (by decide +kernel)

private def localTags610 : Array Nat :=
  #[
  478910702595436325867439794627860162039892277107097607, 392420630219616156131436347588480064728946918620458647598, 71
]

private theorem localCoverage610 :
    indexedCliqueCoverage localPlan610 localIndex610 18039006319175 35113767039999 localTags610 = true := by decide +kernel

theorem localCovered610 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18039006319175 x) (upper : packedSubset x 35113767039999)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan610 localIndex610 localIndexSound610
    localCoverage610 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows610 kept (equal rfl ▸ correct) noClique

private def localKeys611 : List Nat := [18039006317095, 18039006579239, 18039039871527, 18039040133671, 18041153800743, 18041154062887, 18041187355175, 18041187617319, 18047596251687, 18047596513831, 18047629806119, 18047630068263, 18049743735335, 18049743997479, 18049777289767, 18049777551911, 19138517944871, 19138518207015, 19138551499303, 19138551761447, 19140665428519, 19140665690663, 19140698982951, 19140699245095, 19147107879463, 19147108141607, 19147141433895, 19147141696039, 19149255363111, 19149255625255, 19149288917543, 19149289179687, 22437052828199, 22437053090343, 22437086382631, 22437086644775, 22439200311847, 22439200573991, 22439233866279, 22439234128423, 22445642762791, 22445643024935, 22445676317223, 22445676579367, 22447790246439, 22447790508583, 22447823800871, 22447824063015, 23536564455975, 23536564718119, 23536598010407, 23536598272551, 23538711939623, 23538712201767, 23538745494055, 23538745756199, 23545154390567, 23545154652711, 23545187944999, 23545188207143, 23547301874215, 23547302136359, 23547335428647, 23547335690791]

private def localRows611 : List LiftReceipt := [liftRows206[13]'(by decide), liftRows207[13]'(by decide), liftRows206[29]'(by decide), liftRows207[29]'(by decide), liftRows206[21]'(by decide), liftRows207[21]'(by decide), liftRows207[5]'(by decide), liftRows208[5]'(by decide), liftRows206[17]'(by decide), liftRows207[17]'(by decide), liftRows207[1]'(by decide), liftRows208[1]'(by decide), liftRows206[25]'(by decide), liftRows207[25]'(by decide), liftRows207[9]'(by decide), liftRows208[9]'(by decide), liftRows206[15]'(by decide), liftRows207[15]'(by decide), liftRows206[31]'(by decide), liftRows207[31]'(by decide), liftRows206[23]'(by decide), liftRows207[23]'(by decide), liftRows207[7]'(by decide), liftRows208[7]'(by decide), liftRows206[19]'(by decide), liftRows207[19]'(by decide), liftRows207[3]'(by decide), liftRows208[3]'(by decide), liftRows206[27]'(by decide), liftRows207[27]'(by decide), liftRows207[11]'(by decide), liftRows208[11]'(by decide), liftRows206[14]'(by decide), liftRows207[14]'(by decide), liftRows206[30]'(by decide), liftRows207[30]'(by decide), liftRows206[22]'(by decide), liftRows207[22]'(by decide), liftRows207[6]'(by decide), liftRows208[6]'(by decide), liftRows206[18]'(by decide), liftRows207[18]'(by decide), liftRows207[2]'(by decide), liftRows208[2]'(by decide), liftRows206[26]'(by decide), liftRows207[26]'(by decide), liftRows207[10]'(by decide), liftRows208[10]'(by decide), liftRows206[16]'(by decide), liftRows207[16]'(by decide), liftRows207[0]'(by decide), liftRows208[0]'(by decide), liftRows206[24]'(by decide), liftRows207[24]'(by decide), liftRows207[8]'(by decide), liftRows208[8]'(by decide), liftRows206[20]'(by decide), liftRows207[20]'(by decide), liftRows207[4]'(by decide), liftRows208[4]'(by decide), liftRows206[28]'(by decide), liftRows207[28]'(by decide), liftRows207[12]'(by decide), liftRows208[12]'(by decide)]

private theorem alignedRows611 :
    localRows611.map (fun row => row.record.core) = localKeys611 := by rfl

private def localPlan611 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch7[22]'(by decide), batch24[8]'(by decide), batch25[5]'(by decide), batch26[32]'(by decide), batch27[16]'(by decide), batch27[20]'(by decide),
  batch30[20]'(by decide), batch36[1]'(by decide), batch36[5]'(by decide), batch36[10]'(by decide), batch40[18]'(by decide), batch40[25]'(by decide),
  batch40[29]'(by decide), batch41[1]'(by decide), batch65[31]'(by decide), batch66[43]'(by decide), batch67[14]'(by decide), batch70[6]'(by decide),
  batch72[25]'(by decide), batch72[26]'(by decide), batch73[45]'(by decide), batch79[28]'(by decide), batch79[61]'(by decide), batch87[12]'(by decide),
  batch87[53]'(by decide), batch98[2]'(by decide), batch98[5]'(by decide), batch98[9]'(by decide), batch98[60]'(by decide)
]
  ears := #[]
  accepted := localKeys611.contains
  exactCore := true

private def localIndex611 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901576014343, 2, [0, 1, 3, 4, 6], 25⟩, ⟨18039006323239, 3, [0, 3, 4, 8], 31⟩, ⟨17764187390503, 2, [0, 2, 4, 5, 6], 23⟩, ⟨18043293155879, 3, [0, 7, 8, 9], 35⟩, ⟨17781308277287, 3, [0, 3, 7, 9], 21⟩, ⟨17781333443111, 3, [5, 7, 8, 9], 25⟩,
  ⟨18588762128935, 3, [1, 3, 8], 21⟩, ⟨20238021444135, 3, [1, 4, 8], 21⟩, ⟨19963176829479, 3, [0, 1, 8, 9], 18⟩, ⟨20240168665639, 3, [0, 4, 9], 19⟩, ⟨26835099337255, 3, [0, 3, 8], 15⟩, ⟨26562360525351, 3, [0, 4, 8], 17⟩,
  ⟨26568802976295, 2, [0, 1, 6, 8, 9], 14⟩, ⟨31233137459751, 3, [0, 1, 7, 8], 17⟩, ⟨18038998452775, 3, [0, 3, 5, 9], 49⟩, ⟨18039014705703, 3, [0, 6, 8], 26⟩, ⟨18039065037351, 3, [0, 3, 4, 6], 30⟩, ⟨18043292895783, 3, [0, 7, 8, 9], 35⟩,
  ⟨17789890085415, 3, [0, 2, 5, 7], 25⟩, ⟨18066915213863, 3, [0, 7, 9], 23⟩, ⟨18588753742375, 2, [0, 2, 3, 4, 6], 19⟩, ⟨20238029572647, 3, [0, 3, 4, 8], 21⟩, ⟨19971741598247, 3, [0, 3, 4, 6], 26⟩, ⟨26835124765223, 3, [0, 5, 8], 19⟩,
  ⟨27797163624999, 3, [0, 6, 8], 17⟩, ⟨26697652259367, 3, [0, 8, 9], 26⟩, ⟨26835132891687, 3, [0, 3, 6, 8], 30⟩, ⟨27934610965031, 3, [0, 3, 8], 24⟩, ⟨18056186184231, 2, [0, 3, 7, 8, 9], 22⟩
]

private theorem localIndexSound611 : checkSeedIndex localPlan611 localIndex611 = true :=
  index_of_summary_map localPlan611 (by decide +kernel)

private def localTags611 : Array Nat :=
  #[
  3256601254607680139049144342970379946981235082671292421, 3933036917343509541114678676016110845274284495510962215, 3735507663350724516569366089001239435906097305879248938, 4022860808153654682768235350386555791877051681195229224,
  3160818912812650539817429991269970996059417297783029803, 393186889591677277918645955496643433206283911623831126050, 3262545272532124210872792790995369336627168814278770729, 3933019379301560825081129687884745045869737856358416423,
  393857365250536740953397393286279343969110561774910505002, 394809232407110518022615423257660619680043793807268839450, 394809232407111905694138880863553946737989050860905103403, 4124585615851381312716834977226845702996014500202024981,
  394336262708828331893322826267549532637909533628578922543, 4501768496800599000376152045404177440928889952723603462, 4501768587787641452090873116769318396290839498013216779, 393468298808852865271551869608904099145522454761401815066,
  393468298808854248859686924163535864641831024118178185259, 2969248110027757063384221615000955994401290223489388565, 4501768587765340706892342493627707690854269121435074592, 392899540922611611712934147239909006303515739409634234381,
  393468298808854248859686924163535864640683433161906065412, 394048911116359359498938950200264403792371903957895286791, 4124584154349743981813916773542012986712977376370757635, 392995348110091964444064709125856790173093288815942500399,
  4501768587475431019311444392787743353309840422125441030, 394240474520579354776416801837087612330465656319439736844, 4022860717232131899340382847367440085295868219335315474, 394521889493198163861673555099026649747957115085254492203,
  4118643150060188369397556852769197217463928692310736939, 4124585615851381312716834982138786367895530511214051375, 3927078284404074068174510355481939055770433285673189423, 4501768496800599021472777432549956515418479880242397226,
  4022860717232131899340705152469876276221835081371291671, 393468298808852865271552191517847514000203470970586857515, 5987863865601293070007059889536999943439793406279723
]

private theorem localCoverage611 :
    indexedCliqueCoverage localPlan611 localIndex611 18039006317063 35113767037479 localTags611 = true := by decide +kernel

theorem localCovered611 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18039006317063 x) (upper : packedSubset x 35113767037479)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan611 localIndex611 localIndexSound611
    localCoverage611 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows611 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8

namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys612 : List Nat := [18039006317079, 18039006579223, 18039039871511, 18039040133655, 18041153800727, 18041154062871, 18041187355159, 18041187617303, 18047596251671, 18047596513815, 18047629806103, 18047630068247, 18049743735319, 18049743997463, 18049777289751, 18049777551895, 19138517944855, 19138518206999, 19138551499287, 19138551761431, 19140665428503, 19140665690647, 19140698982935, 19140699245079, 19147107879447, 19147108141591, 19147141433879, 19147141696023, 19149255363095, 19149255625239, 19149288917527, 19149289179671, 22437052828183, 22437053090327, 22437086382615, 22437086644759, 22439200311831, 22439200573975, 22439233866263, 22439234128407, 22445642762775, 22445643024919, 22445676317207, 22445676579351, 22447790246423, 22447790508567, 22447823800855, 22447824062999, 23536564455959, 23536564718103, 23536598010391, 23536598272535, 23538711939607, 23538712201751, 23538745494039, 23538745756183, 23545154390551, 23545154652695, 23545187944983, 23545188207127, 23547301874199, 23547302136343, 23547335428631, 23547335690775]

private def localRows612 : List LiftReceipt := [liftRows208[13]'(by decide), liftRows209[13]'(by decide), liftRows208[29]'(by decide), liftRows209[29]'(by decide), liftRows208[21]'(by decide), liftRows209[21]'(by decide), liftRows209[5]'(by decide), liftRows210[5]'(by decide), liftRows208[17]'(by decide), liftRows209[17]'(by decide), liftRows209[1]'(by decide), liftRows210[1]'(by decide), liftRows208[25]'(by decide), liftRows209[25]'(by decide), liftRows209[9]'(by decide), liftRows210[9]'(by decide), liftRows208[15]'(by decide), liftRows209[15]'(by decide), liftRows208[31]'(by decide), liftRows209[31]'(by decide), liftRows208[23]'(by decide), liftRows209[23]'(by decide), liftRows209[7]'(by decide), liftRows210[7]'(by decide), liftRows208[19]'(by decide), liftRows209[19]'(by decide), liftRows209[3]'(by decide), liftRows210[3]'(by decide), liftRows208[27]'(by decide), liftRows209[27]'(by decide), liftRows209[11]'(by decide), liftRows210[11]'(by decide), liftRows208[14]'(by decide), liftRows209[14]'(by decide), liftRows208[30]'(by decide), liftRows209[30]'(by decide), liftRows208[22]'(by decide), liftRows209[22]'(by decide), liftRows209[6]'(by decide), liftRows210[6]'(by decide), liftRows208[18]'(by decide), liftRows209[18]'(by decide), liftRows209[2]'(by decide), liftRows210[2]'(by decide), liftRows208[26]'(by decide), liftRows209[26]'(by decide), liftRows209[10]'(by decide), liftRows210[10]'(by decide), liftRows208[16]'(by decide), liftRows209[16]'(by decide), liftRows209[0]'(by decide), liftRows210[0]'(by decide), liftRows208[24]'(by decide), liftRows209[24]'(by decide), liftRows209[8]'(by decide), liftRows210[8]'(by decide), liftRows208[20]'(by decide), liftRows209[20]'(by decide), liftRows209[4]'(by decide), liftRows210[4]'(by decide), liftRows208[28]'(by decide), liftRows209[28]'(by decide), liftRows209[12]'(by decide), liftRows210[12]'(by decide)]

private theorem alignedRows612 :
    localRows612.map (fun row => row.record.core) = localKeys612 := by rfl

private def localPlan612 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[34]'(by decide), batch1[0]'(by decide), batch1[31]'(by decide), batch1[33]'(by decide), batch6[29]'(by decide), batch7[22]'(by decide),
  batch7[51]'(by decide), batch10[1]'(by decide), batch17[59]'(by decide), batch18[39]'(by decide), batch19[17]'(by decide), batch22[17]'(by decide),
  batch22[30]'(by decide), batch24[7]'(by decide), batch25[7]'(by decide), batch28[18]'(by decide), batch34[7]'(by decide), batch34[12]'(by decide),
  batch35[4]'(by decide), batch39[34]'(by decide), batch40[17]'(by decide), batch62[37]'(by decide), batch70[19]'(by decide)
]
  ears := #[]
  accepted := localKeys612.contains
  exactCore := true

private def localIndex612 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨26699799478807, 3, [0, 4, 8], 17⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17901567887895, 3, [3, 5, 6, 9], 29⟩, ⟨17901576014343, 2, [0, 1, 3, 4, 6], 25⟩,
  ⟨17901584140823, 3, [0, 6, 8, 9], 26⟩, ⟨17901659638295, 3, [0, 3, 4, 6], 25⟩, ⟨17905854204439, 3, [0, 4, 5, 7], 35⟩, ⟨17905887496727, 3, [0, 3, 9], 23⟩, ⟨17908001425943, 2, [0, 3, 4, 7, 9], 21⟩, ⟨17920886327831, 3, [0, 4, 7, 9], 31⟩,
  ⟨17927329038871, 3, [0, 1, 5, 7], 25⟩, ⟨18039006323223, 3, [0, 3, 4, 8], 39⟩, ⟨18039073423895, 3, [0, 6, 8, 9], 25⟩, ⟨18451323177495, 3, [6, 8, 9], 25⟩, ⟨20100590619159, 3, [0, 6, 8, 9], 20⟩, ⟨20100590879255, 2, [0, 1, 4, 6], 16⟩,
  ⟨20102729714199, 2, [0, 1, 4, 6, 7], 16⟩, ⟨26697685551639, 3, [0, 3, 6, 8], 20⟩, ⟨26835099337239, 3, [0, 8, 9], 19⟩, ⟨17918747232791, 3, [0, 7, 8, 9], 29⟩, ⟨18043301282327, 3, [0, 3, 8, 9], 39⟩
]

private theorem localIndexSound612 : checkSeedIndex localPlan612 localIndex612 = true :=
  index_of_summary_map localPlan612 (by decide +kernel)

private def localTags612 : Array Nat :=
  #[
  3831295851486814617343983044943342565509482891107762189, 4118643150061574020364654231499204286937184931920085033, 3927078284404074089380173897428787086132836527093579823, 4501768496800599021519506519713519678782872976792158250,
  3735507572652208844917146488426161818845772924777598979, 4022860808042147553951913025282153308571589264236150824, 3831295851488200948886521169282781971255342184440725547, 4118643150061574020276385184904111885210773167551414313,
  2969248201127690253229698055901969177881837027320856623, 4501768587631536235701158754778493381218378952399192096, 393761582817729605702695797140854522784890878932500353043, 392606270067117183314319051672317644554526425519763886081,
  392420647757904792209304943636897464693030007249035661328, 4124571000835008003687652940378518540165800472977870857, 393857368082819202941442616325368633825409528697254510639, 4501768587274724312524668784513921888856005168569847823,
  393761585740376068441325142310309016496865142963566546947, 3160818821779622307883271846162133182897543655757320193, 393857369544320840272350726825912001369321061360142319650, 3262570118260667924949400230470847594135573430144729129,
  3933029609612315434614780871579452481282339445980790823, 3070989176064243940018263258896292075723612971739054122, 394234546579287189886042428467726384598746728405315747873, 393378457470945978530579148184840838549093494236430012432,
  393857344698793005646912848316674753122824708771692347426, 393091108711004773301018841099325790094417080817382195241, 4501768496800599000376152045404177440928872420400041984, 4501768587631536235701158754778568497507539158601240595,
  392606270067115802788725299406132050229735788143921074195, 392606270067117183314319051672317644555672609062497746987, 4118643150060188369397556847851211905023518592484708369, 4124595846362842629037262407943495843380408281281527855,
  4501768496800599000376152045404252409644941938345050159, 4501768587274724312524668784513997023587405848587735043, 1398241534420175785471145017863449183588355
]

private theorem localCoverage612 :
    indexedCliqueCoverage localPlan612 localIndex612 18039006317079 35113767037463 localTags612 = true := by decide +kernel

theorem localCovered612 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18039006317079 x) (upper : packedSubset x 35113767037463)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan612 localIndex612 localIndexSound612
    localCoverage612 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows612 kept (equal rfl ▸ correct) noClique

private def localKeys613 : List Nat := [18039006317111, 18039006579255, 18039039871543, 18039040133687, 18041153800759, 18041154062903, 18041187355191, 18041187617335, 18047596251703, 18047596513847, 18047629806135, 18047630068279, 18049743735351, 18049743997495, 18049777289783, 18049777551927, 19138517944887, 19138518207031, 19138551499319, 19138551761463, 19140665428535, 19140665690679, 19140698982967, 19140699245111, 19147107879479, 19147108141623, 19147141433911, 19147141696055, 19149255363127, 19149255625271, 19149288917559, 19149289179703, 22437052828215, 22437053090359, 22437086382647, 22437086644791, 22439200311863, 22439200574007, 22439233866295, 22439234128439, 22445642762807, 22445643024951, 22445676317239, 22445676579383, 22447790246455, 22447790508599, 22447823800887, 22447824063031, 23536564455991, 23536564718135, 23536598010423, 23536598272567, 23538711939639, 23538712201783, 23538745494071, 23538745756215, 23545154390583, 23545154652727, 23545187945015, 23545188207159, 23547301874231, 23547302136375, 23547335428663, 23547335690807]

private def localRows613 : List LiftReceipt := [liftRows210[13]'(by decide), liftRows211[13]'(by decide), liftRows210[29]'(by decide), liftRows211[29]'(by decide), liftRows210[21]'(by decide), liftRows211[21]'(by decide), liftRows211[5]'(by decide), liftRows212[5]'(by decide), liftRows210[17]'(by decide), liftRows211[17]'(by decide), liftRows211[1]'(by decide), liftRows212[1]'(by decide), liftRows210[25]'(by decide), liftRows211[25]'(by decide), liftRows211[9]'(by decide), liftRows212[9]'(by decide), liftRows210[15]'(by decide), liftRows211[15]'(by decide), liftRows210[31]'(by decide), liftRows211[31]'(by decide), liftRows210[23]'(by decide), liftRows211[23]'(by decide), liftRows211[7]'(by decide), liftRows212[7]'(by decide), liftRows210[19]'(by decide), liftRows211[19]'(by decide), liftRows211[3]'(by decide), liftRows212[3]'(by decide), liftRows210[27]'(by decide), liftRows211[27]'(by decide), liftRows211[11]'(by decide), liftRows212[11]'(by decide), liftRows210[14]'(by decide), liftRows211[14]'(by decide), liftRows210[30]'(by decide), liftRows211[30]'(by decide), liftRows210[22]'(by decide), liftRows211[22]'(by decide), liftRows211[6]'(by decide), liftRows212[6]'(by decide), liftRows210[18]'(by decide), liftRows211[18]'(by decide), liftRows211[2]'(by decide), liftRows212[2]'(by decide), liftRows210[26]'(by decide), liftRows211[26]'(by decide), liftRows211[10]'(by decide), liftRows212[10]'(by decide), liftRows210[16]'(by decide), liftRows211[16]'(by decide), liftRows211[0]'(by decide), liftRows212[0]'(by decide), liftRows210[24]'(by decide), liftRows211[24]'(by decide), liftRows211[8]'(by decide), liftRows212[8]'(by decide), liftRows210[20]'(by decide), liftRows211[20]'(by decide), liftRows211[4]'(by decide), liftRows212[4]'(by decide), liftRows210[28]'(by decide), liftRows211[28]'(by decide), liftRows211[12]'(by decide), liftRows212[12]'(by decide)]

private theorem alignedRows613 :
    localRows613.map (fun row => row.record.core) = localKeys613 := by rfl

private def localPlan613 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[34]'(by decide), batch1[0]'(by decide), batch1[31]'(by decide), batch1[33]'(by decide), batch1[52]'(by decide), batch3[22]'(by decide),
  batch7[22]'(by decide), batch8[63]'(by decide), batch17[56]'(by decide), batch19[17]'(by decide), batch21[25]'(by decide), batch27[31]'(by decide),
  batch34[7]'(by decide), batch34[12]'(by decide), batch35[4]'(by decide), batch36[27]'(by decide), batch39[23]'(by decide), batch39[34]'(by decide),
  batch40[17]'(by decide), batch40[59]'(by decide), batch58[26]'(by decide), batch67[14]'(by decide), batch94[53]'(by decide)
]
  ears := #[]
  accepted := localKeys613.contains
  exactCore := true

private def localIndex613 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨26699799478807, 3, [0, 4, 8], 17⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17901558983223, 3, [0, 1, 4, 9], 35⟩, ⟨17901559499319, 2, [0, 3, 4, 5, 9], 26⟩,
  ⟨17901576014343, 2, [0, 1, 3, 4, 6], 25⟩, ⟨17901626083895, 3, [0, 3, 4, 6], 25⟩, ⟨17905854202423, 3, [0, 5, 7, 9], 39⟩, ⟨17908001425943, 2, [0, 3, 4, 7, 9], 21⟩, ⟨17918738844215, 3, [0, 3, 6, 7], 25⟩, ⟨18451314788919, 2, [0, 1, 4, 8, 9], 18⟩,
  ⟨20100590619159, 3, [0, 6, 8, 9], 20⟩, ⟨20100590879255, 2, [0, 1, 4, 6], 16⟩, ⟨20102729714199, 2, [0, 1, 4, 6, 7], 16⟩, ⟨21200102244887, 3, [6, 8, 9], 27⟩, ⟨26697660383799, 3, [0, 1, 8, 9], 17⟩, ⟨26697685551639, 3, [0, 3, 6, 8], 20⟩,
  ⟨26835099337239, 3, [0, 8, 9], 19⟩, ⟨31095698506295, 3, [0, 1, 7, 8], 22⟩, ⟨17905853942327, 3, [0, 3, 7, 9], 45⟩, ⟨18039065037351, 3, [0, 3, 4, 6], 30⟩, ⟨18039014705703, 3, [0, 3, 6], 30⟩
]

private theorem localIndexSound613 : checkSeedIndex localPlan613 localIndex613 = true :=
  index_of_summary_map localPlan613 (by decide +kernel)

private def localTags613 : Array Nat :=
  #[
  3831295851486814617343983044943342565509482891107762189, 4118643150061572659214417360311211049137656924692152361, 3927078284404074089323058315067418184989704029178167343, 4501768496800599021498737332279380368268750991475277866,
  3735507572652208844906761023194468729615563591598673923, 4022860807952950017675661267731425849474714726503612456, 3831295851488200608583384743995111288670033203549896747, 4118643150061572659146917501150258050159087514188120105,
  2969248200971584696552424159199152950273580936156348463, 4501768587564634000105566885353886226400433867881250848, 393378453086461982674097476164588218158780143618124156945, 392606270067117183314319051672317644554526425519763886081,
  392420641911875942140494740199016598109625280263799509004, 4124592923359567967231425995651009284411095311966015508, 393665803217207692172331601945888110089634085985278033967, 4501768587274724312524668784513921888856005168569847819,
  393378456009153046903123882738782108335828379559290343427, 3160818821779622307883271846162133201348791389223718913, 393474242736101093395934534474320619330336215282414452770, 3262554041653452943083325219900621296282784901712445481,
  3933023763605766111003108056840121616150260822250618919, 3070989176019641088476157438283762302794295032666587178, 394042984636678959223265505824348011364788104923334180897, 393282670653568408577442119890539124890153462642927800332,
  393570001784880651485970658249084070150896195186282922018, 393091107249413931628192332719320960651545037988352884777, 4501768496800599000376152045404177440928872420400041984, 4501768587586934745304097508495496987174703190797651985,
  392606270067115802788725299406132050229735788126741008401, 392606270067117183314319051672317644555671764637567615019, 4118643150060188369397556847851211905023518592484446221, 4124592923359567967231426000570203596462036934473089071,
  4501768496800599000376152045404252409643816021258338351, 4501768587274724312524668784513996949800429553749528579, 1395178998310263425997316539264635962724355
]

private theorem localCoverage613 :
    indexedCliqueCoverage localPlan613 localIndex613 18039006317111 35113767037495 localTags613 = true := by decide +kernel

theorem localCovered613 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18039006317111 x) (upper : packedSubset x 35113767037495)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan613 localIndex613 localIndexSound613
    localCoverage613 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows613 kept (equal rfl ▸ correct) noClique

private def localKeys614 : List Nat := []

private def localRows614 : List LiftReceipt := []

private theorem alignedRows614 :
    localRows614.map (fun row => row.record.core) = localKeys614 := by rfl

private def localPlan614 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch24[4]'(by decide)
]
  ears := #[]
  accepted := localKeys614.contains
  exactCore := true

private def localIndex614 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨18039006317071, 3, [6, 8, 9], 32⟩
]

private theorem localIndexSound614 : checkSeedIndex localPlan614 localIndex614 = true :=
  index_of_summary_map localPlan614 (by decide +kernel)

private def localTags614 : Array Nat :=
  #[
  4096
]

private theorem localCoverage614 :
    indexedCliqueCoverage localPlan614 localIndex614 18039006317071 35113767037503 localTags614 = true := by decide +kernel

theorem localCovered614 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18039006317071 x) (upper : packedSubset x 35113767037503)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan614 localIndex614 localIndexSound614
    localCoverage614 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows614 kept (equal rfl ▸ correct) noClique

private def localKeys615 : List Nat := []

private def localRows615 : List LiftReceipt := []

private theorem alignedRows615 :
    localRows615.map (fun row => row.record.core) = localKeys615 := by rfl

private def localPlan615 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch23[63]'(by decide), batch24[8]'(by decide), batch65[58]'(by decide), batch65[59]'(by decide)
]
  ears := #[]
  accepted := localKeys615.contains
  exactCore := true

private def localIndex615 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨18039006315279, 3, [5, 6, 8], 35⟩, ⟨18039006323239, 3, [0, 3, 4, 8], 31⟩, ⟨18039006317335, 3, [0, 3, 8, 9], 45⟩, ⟨18039006317351, 3, [0, 3, 4, 9], 29⟩
]

private theorem localIndexSound615 : checkSeedIndex localPlan615 localIndex615 = true :=
  index_of_summary_map localPlan615 (by decide +kernel)

private def localTags615 : Array Nat :=
  #[
  1393817853265292959277719522121045051179011
]

private theorem localCoverage615 :
    indexedCliqueCoverage localPlan615 localIndex615 18039006317319 35113767037759 localTags615 = true := by decide +kernel

theorem localCovered615 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18039006317319 x) (upper : packedSubset x 35113767037759)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan615 localIndex615 localIndexSound615
    localCoverage615 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows615 kept (equal rfl ▸ correct) noClique

private def localKeys616 : List Nat := [18039006317207, 18039039871639, 22437052828311]

private def localRows616 : List LiftReceipt := [liftRows212[13]'(by decide), liftRows212[15]'(by decide), liftRows212[14]'(by decide)]

private theorem alignedRows616 :
    localRows616.map (fun row => row.record.core) = localKeys616 := by rfl

private def localPlan616 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch1[0]'(by decide), batch6[1]'(by decide), batch6[24]'(by decide), batch6[29]'(by decide), batch15[26]'(by decide), batch18[16]'(by decide),
  batch24[7]'(by decide), batch25[7]'(by decide), batch27[32]'(by decide), batch31[2]'(by decide), batch34[4]'(by decide), batch39[34]'(by decide),
  batch40[17]'(by decide), batch44[0]'(by decide), batch60[21]'(by decide), batch62[37]'(by decide), batch65[57]'(by decide), batch65[58]'(by decide),
  batch81[62]'(by decide), batch94[54]'(by decide), batch98[51]'(by decide)
]
  ears := #[]
  accepted := localKeys616.contains
  exactCore := true

private def localIndex616 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨17901567363727, 3, [1, 4, 8, 9], 33⟩, ⟨17901567623831, 3, [3, 4, 5, 9], 29⟩, ⟨17901567887895, 3, [3, 5, 6, 9], 29⟩, ⟨17903706458775, 3, [0, 3, 4, 9], 27⟩, ⟨17905862328983, 3, [0, 3, 5, 9], 35⟩,
  ⟨18039006323223, 3, [0, 3, 4, 8], 39⟩, ⟨18039073423895, 3, [0, 6, 8, 9], 25⟩, ⟨18451314789015, 2, [0, 2, 3, 5, 6], 18⟩, ⟨19001078989463, 3, [0, 3, 5, 8], 24⟩, ⟨20100590617239, 3, [0, 6, 8, 9], 20⟩, ⟨26697685551639, 3, [0, 3, 6, 8], 20⟩,
  ⟨26835099337239, 3, [0, 8, 9], 19⟩, ⟨17901567363767, 3, [0, 3, 6, 9], 47⟩, ⟨17910157298327, 3, [0, 3, 6, 9], 24⟩, ⟨17918747232791, 3, [0, 7, 8, 9], 29⟩, ⟨18039006317223, 3, [0, 3, 8, 9], 43⟩, ⟨18039006317335, 3, [0, 3, 8, 9], 45⟩,
  ⟨22299647427223, 3, [0, 3, 5, 8], 32⟩, ⟨18039014705687, 3, [0, 4, 6, 8], 41⟩, ⟨18039106978327, 3, [0, 6, 8], 28⟩
]

private theorem localIndexSound616 : checkSeedIndex localPlan616 localIndex616 = true :=
  index_of_summary_map localPlan616 (by decide +kernel)

private def localTags616 : Array Nat :=
  #[
  2394559359065967566777140795212733427419578630328745992, 393468298808852865271551869608904099144377397075358187546, 2496301886559488922808667087438740532424260801807712299, 394048918333414340380365838494098805893705912776961032223,
  392899533614614192953868740415190588870490340745001111562, 1394158213517850298424816805883232812863501
]

private theorem localCoverage616 :
    indexedCliqueCoverage localPlan616 localIndex616 18039006317191 35113767037887 localTags616 = true := by decide +kernel

theorem localCovered616 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18039006317191 x) (upper : packedSubset x 35113767037887)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan616 localIndex616 localIndexSound616
    localCoverage616 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows616 kept (equal rfl ▸ correct) noClique

private def localKeys617 : List Nat := []

private def localRows617 : List LiftReceipt := []

private theorem alignedRows617 :
    localRows617.map (fun row => row.record.core) = localKeys617 := by rfl

private def localPlan617 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch6[1]'(by decide), batch22[36]'(by decide), batch23[58]'(by decide), batch23[59]'(by decide), batch23[60]'(by decide)
]
  ears := #[]
  accepted := localKeys617.contains
  exactCore := true

private def localIndex617 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901567363727, 3, [1, 4, 8, 9], 33⟩, ⟨18038997926735, 3, [1, 2, 8, 9], 35⟩, ⟨18039006315087, 2, [1, 2, 6, 8, 9], 31⟩, ⟨18039006315095, 3, [0, 3, 8, 9], 39⟩, ⟨18039006315111, 3, [0, 3, 8, 9], 39⟩
]

private theorem localIndexSound617 : checkSeedIndex localPlan617 localIndex617 = true :=
  index_of_summary_map localPlan617 (by decide +kernel)

private def localTags617 : Array Nat :=
  #[
  478910702595436325867439794627860162039892277107097607, 392324849248312038077788950899283170404971028900298883118, 71
]

private theorem localCoverage617 :
    indexedCliqueCoverage localPlan617 localIndex617 18039006317127 35113767037951 localTags617 = true := by decide +kernel

theorem localCovered617 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18039006317127 x) (upper : packedSubset x 35113767037951)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan617 localIndex617 localIndexSound617
    localCoverage617 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows617 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8

namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys618 : List Nat := [18039006321191, 18039006583335, 18039039875623, 18039040137767, 18041153804839, 18041154066983, 18041187359271, 18041187621415, 18047596255783, 18047596517927, 18047629810215, 18047630072359, 18049743739431, 18049744001575, 18049777293863, 18049777556007, 19138517948967, 19138518211111, 19138551503399, 19138551765543, 19140665432615, 19140665694759, 19140698987047, 19140699249191, 19147107883559, 19147108145703, 19147141437991, 19147141700135, 19149255367207, 19149255629351, 19149288921639, 19149289183783, 22437052832295, 22437053094439, 22437086386727, 22437086648871, 22439200315943, 22439200578087, 22439233870375, 22439234132519, 22445642766887, 22445643029031, 22445676321319, 22445676583463, 22447790250535, 22447790512679, 22447823804967, 22447824067111, 23536564460071, 23536564722215, 23536598014503, 23536598276647, 23538711943719, 23538712205863, 23538745498151, 23538745760295, 23545154394663, 23545154656807, 23545187949095, 23545188211239, 23547301878311, 23547302140455, 23547335432743, 23547335694887]

private def localRows618 : List LiftReceipt := [liftRows212[16]'(by decide), liftRows213[16]'(by decide), liftRows213[0]'(by decide), liftRows214[0]'(by decide), liftRows212[24]'(by decide), liftRows213[24]'(by decide), liftRows213[8]'(by decide), liftRows214[8]'(by decide), liftRows212[20]'(by decide), liftRows213[20]'(by decide), liftRows213[4]'(by decide), liftRows214[4]'(by decide), liftRows212[28]'(by decide), liftRows213[28]'(by decide), liftRows213[12]'(by decide), liftRows214[12]'(by decide), liftRows212[18]'(by decide), liftRows213[18]'(by decide), liftRows213[2]'(by decide), liftRows214[2]'(by decide), liftRows212[26]'(by decide), liftRows213[26]'(by decide), liftRows213[10]'(by decide), liftRows214[10]'(by decide), liftRows212[22]'(by decide), liftRows213[22]'(by decide), liftRows213[6]'(by decide), liftRows214[6]'(by decide), liftRows212[30]'(by decide), liftRows213[30]'(by decide), liftRows213[14]'(by decide), liftRows214[14]'(by decide), liftRows212[17]'(by decide), liftRows213[17]'(by decide), liftRows213[1]'(by decide), liftRows214[1]'(by decide), liftRows212[25]'(by decide), liftRows213[25]'(by decide), liftRows213[9]'(by decide), liftRows214[9]'(by decide), liftRows212[21]'(by decide), liftRows213[21]'(by decide), liftRows213[5]'(by decide), liftRows214[5]'(by decide), liftRows212[29]'(by decide), liftRows213[29]'(by decide), liftRows213[13]'(by decide), liftRows214[13]'(by decide), liftRows212[19]'(by decide), liftRows213[19]'(by decide), liftRows213[3]'(by decide), liftRows214[3]'(by decide), liftRows212[27]'(by decide), liftRows213[27]'(by decide), liftRows213[11]'(by decide), liftRows214[11]'(by decide), liftRows212[23]'(by decide), liftRows213[23]'(by decide), liftRows213[7]'(by decide), liftRows214[7]'(by decide), liftRows212[31]'(by decide), liftRows213[31]'(by decide), liftRows213[15]'(by decide), liftRows214[15]'(by decide)]

private theorem alignedRows618 :
    localRows618.map (fun row => row.record.core) = localKeys618 := by rfl

private def localPlan618 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch7[22]'(by decide), batch24[8]'(by decide), batch25[5]'(by decide), batch26[32]'(by decide), batch27[16]'(by decide), batch27[20]'(by decide),
  batch30[20]'(by decide), batch36[1]'(by decide), batch36[10]'(by decide), batch40[25]'(by decide), batch40[29]'(by decide), batch41[1]'(by decide),
  batch65[31]'(by decide), batch67[14]'(by decide), batch70[6]'(by decide), batch72[4]'(by decide), batch72[25]'(by decide), batch73[45]'(by decide),
  batch79[28]'(by decide), batch79[61]'(by decide), batch87[10]'(by decide), batch87[53]'(by decide), batch88[5]'(by decide), batch94[48]'(by decide),
  batch97[21]'(by decide), batch98[2]'(by decide), batch98[3]'(by decide), batch98[60]'(by decide)
]
  ears := #[]
  accepted := localKeys618.contains
  exactCore := true

private def localIndex618 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901576014343, 2, [0, 1, 3, 4, 6], 25⟩, ⟨18039006323239, 3, [0, 3, 4, 8], 31⟩, ⟨17764187390503, 2, [0, 2, 4, 5, 6], 23⟩, ⟨18043293155879, 3, [0, 7, 8, 9], 35⟩, ⟨17781308277287, 3, [0, 3, 7, 9], 21⟩, ⟨17781333443111, 3, [5, 7, 8, 9], 25⟩,
  ⟨18588762128935, 3, [1, 3, 8], 21⟩, ⟨20238021444135, 3, [1, 4, 8], 21⟩, ⟨20240168665639, 3, [0, 4, 9], 19⟩, ⟨26562360525351, 3, [0, 4, 8], 17⟩, ⟨26568802976295, 2, [0, 1, 6, 8, 9], 14⟩, ⟨31233137459751, 3, [0, 1, 7, 8], 17⟩,
  ⟨18038998452775, 3, [0, 3, 5, 9], 49⟩, ⟨18039065037351, 3, [0, 3, 4, 6], 30⟩, ⟨18043292895783, 3, [0, 7, 8, 9], 35⟩, ⟨17783447376423, 3, [0, 4, 7, 9], 31⟩, ⟨17789890085415, 3, [0, 2, 5, 7], 25⟩, ⟨18588753742375, 2, [0, 2, 3, 4, 6], 19⟩,
  ⟨20238029572647, 3, [0, 3, 4, 8], 21⟩, ⟨19971741598247, 3, [0, 3, 4, 6], 26⟩, ⟨26560246600231, 3, [0, 3, 6, 8], 20⟩, ⟨27797163624999, 3, [0, 6, 8], 17⟩, ⟨27659724673575, 3, [0, 3, 8], 26⟩, ⟨18039014707751, 3, [0, 4, 6, 8], 41⟩,
  ⟨21062663295527, 3, [0, 3, 4, 8], 28⟩, ⟨26697652259367, 3, [0, 8, 9], 26⟩, ⟨26835099341351, 3, [0, 3, 8], 19⟩, ⟨18056186184231, 2, [0, 3, 7, 8, 9], 22⟩
]

private theorem localIndexSound618 : checkSeedIndex localPlan618 localIndex618 = true :=
  index_of_summary_map localPlan618 (by decide +kernel)

private def localTags618 : Array Nat :=
  #[
  3256601254607680139049144342970379946981235082671292421, 3933032532793996058008864086329141488109330301404577831, 3735507663350724516553789911479097581398699733857009706, 4022860808086751766607909639082603858670662474791452712,
  3160818912745756130716277065743118104425201096362754091, 393091130542897719828531947269001959971295974275024355362, 3262561349050137913320233835682026450883384244609613865, 3933032532771695312810332195537005541607280443195392039,
  393570017952030275562042785196359188560948247899100872746, 394234546579285809700731043122479253736186766636449988634, 394234546579287196011125033044618726940636408742845284395, 4124582692848106650910998569857180270429975192631906322,
  394048916871912703070564415198872114578157919725760938031, 4501768496800599000376152045404177440928889939838701585, 4501768587653836980899689377920104252673957142503034900, 393276736866244629164257076230510310497570112418373308436,
  393276736866246012071827396943265149067128622430848745515, 2969248110027757063384221456554302317088455423740153875, 4501768587765340706892342493627707690854269121435074592, 392899540922544709477338555212028074120169119138028392473,
  393276736866246012071827396943265149065981875908096692251, 393857365250269133351011523220524430245144333660994473991, 4124604615372666614454771625129671014675252559426359299, 392995343725587052451340377624226687541358638359157211183,
  4501768587430829528914383146504671916764543699112628241, 393953149144642047095912568808975525488859406695120965642, 4022860717232131899340382847367440085295868219335315471, 394234546579285809700731365031432339998569757599436046379,
  4118643150060188369397556852769197420378113490230902827, 4124582692848106650910998574769120898436003051929731119, 3927078284404074068174510355481939055769588912282533935, 4501768496800599021472777194865468972624622674680414250,
  4022860717232131899340705152466249812356796021979418644, 393276736866244629164257399090189257671783950435901964331, 5987863820999802672945813606465508057066415745597483
]

private theorem localCoverage618 :
    indexedCliqueCoverage localPlan618 localIndex618 18039006321159 35113767041575 localTags618 = true := by decide +kernel

theorem localCovered618 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18039006321159 x) (upper : packedSubset x 35113767041575)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan618 localIndex618 localIndexSound618
    localCoverage618 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows618 kept (equal rfl ▸ correct) noClique

private def localKeys619 : List Nat := [18039006321175, 18039006583319, 18039039875607, 18039040137751, 18041153804823, 18041154066967, 18041187359255, 18041187621399, 18047596255767, 18047596517911, 18047629810199, 18047630072343, 18049743739415, 18049744001559, 18049777293847, 18049777555991, 19138517948951, 19138518211095, 19138551503383, 19138551765527, 19140665432599, 19140665694743, 19140698987031, 19140699249175, 19147107883543, 19147108145687, 19147141437975, 19147141700119, 19149255367191, 19149255629335, 19149288921623, 19149289183767, 22437052832279, 22437053094423, 22437086386711, 22437086648855, 22439200315927, 22439200578071, 22439233870359, 22439234132503, 22445642766871, 22445643029015, 22445676321303, 22445676583447, 22447790250519, 22447790512663, 22447823804951, 22447824067095, 23536564460055, 23536564722199, 23536598014487, 23536598276631, 23538711943703, 23538712205847, 23538745498135, 23538745760279, 23545154394647, 23545154656791, 23545187949079, 23545188211223, 23547301878295, 23547302140439, 23547335432727, 23547335694871]

private def localRows619 : List LiftReceipt := [liftRows214[16]'(by decide), liftRows215[16]'(by decide), liftRows215[0]'(by decide), liftRows216[0]'(by decide), liftRows214[24]'(by decide), liftRows215[24]'(by decide), liftRows215[8]'(by decide), liftRows216[8]'(by decide), liftRows214[20]'(by decide), liftRows215[20]'(by decide), liftRows215[4]'(by decide), liftRows216[4]'(by decide), liftRows214[28]'(by decide), liftRows215[28]'(by decide), liftRows215[12]'(by decide), liftRows216[12]'(by decide), liftRows214[18]'(by decide), liftRows215[18]'(by decide), liftRows215[2]'(by decide), liftRows216[2]'(by decide), liftRows214[26]'(by decide), liftRows215[26]'(by decide), liftRows215[10]'(by decide), liftRows216[10]'(by decide), liftRows214[22]'(by decide), liftRows215[22]'(by decide), liftRows215[6]'(by decide), liftRows216[6]'(by decide), liftRows214[30]'(by decide), liftRows215[30]'(by decide), liftRows215[14]'(by decide), liftRows216[14]'(by decide), liftRows214[17]'(by decide), liftRows215[17]'(by decide), liftRows215[1]'(by decide), liftRows216[1]'(by decide), liftRows214[25]'(by decide), liftRows215[25]'(by decide), liftRows215[9]'(by decide), liftRows216[9]'(by decide), liftRows214[21]'(by decide), liftRows215[21]'(by decide), liftRows215[5]'(by decide), liftRows216[5]'(by decide), liftRows214[29]'(by decide), liftRows215[29]'(by decide), liftRows215[13]'(by decide), liftRows216[13]'(by decide), liftRows214[19]'(by decide), liftRows215[19]'(by decide), liftRows215[3]'(by decide), liftRows216[3]'(by decide), liftRows214[27]'(by decide), liftRows215[27]'(by decide), liftRows215[11]'(by decide), liftRows216[11]'(by decide), liftRows214[23]'(by decide), liftRows215[23]'(by decide), liftRows215[7]'(by decide), liftRows216[7]'(by decide), liftRows214[31]'(by decide), liftRows215[31]'(by decide), liftRows215[15]'(by decide), liftRows216[15]'(by decide)]

private theorem alignedRows619 :
    localRows619.map (fun row => row.record.core) = localKeys619 := by rfl

private def localPlan619 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[34]'(by decide), batch1[0]'(by decide), batch1[31]'(by decide), batch1[33]'(by decide), batch3[31]'(by decide), batch6[59]'(by decide),
  batch10[2]'(by decide), batch17[44]'(by decide), batch21[45]'(by decide), batch22[17]'(by decide), batch22[57]'(by decide), batch24[62]'(by decide),
  batch27[8]'(by decide), batch27[37]'(by decide), batch33[52]'(by decide), batch34[7]'(by decide), batch35[4]'(by decide), batch36[27]'(by decide),
  batch39[34]'(by decide), batch40[17]'(by decide), batch62[37]'(by decide), batch87[54]'(by decide)
]
  ears := #[]
  accepted := localKeys619.contains
  exactCore := true

private def localIndex619 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨26699799478807, 3, [0, 4, 8], 17⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17901559503383, 2, [0, 3, 4, 5, 9], 26⟩, ⟨17901575756311, 3, [0, 3, 4, 6], 29⟩,
  ⟨17901659640343, 3, [0, 6, 8, 9], 30⟩, ⟨17905853946391, 3, [0, 3, 7, 9], 41⟩, ⟨17918739108375, 3, [0, 4, 7, 9], 31⟩, ⟨17920886327831, 3, [0, 4, 7, 9], 31⟩, ⟨18038997938711, 3, [0, 3, 4, 6], 33⟩, ⟨18039065039383, 3, [0, 3, 4, 6], 30⟩,
  ⟨18056177799703, 3, [0, 3, 6, 7], 21⟩, ⟨18451314792983, 3, [0, 4, 8], 26⟩, ⟨20100582494743, 2, [0, 1, 4, 8, 9], 16⟩, ⟨20100590619159, 3, [0, 6, 8, 9], 20⟩, ⟨20102729714199, 2, [0, 1, 4, 6, 7], 16⟩, ⟨21200102244887, 3, [6, 8, 9], 27⟩,
  ⟨26697685551639, 3, [0, 3, 6, 8], 20⟩, ⟨26835099337239, 3, [0, 8, 9], 19⟩, ⟨17918747232791, 3, [0, 7, 8, 9], 29⟩, ⟨27797163624983, 3, [0, 3, 8], 26⟩
]

private theorem localIndexSound619 : checkSeedIndex localPlan619 localIndex619 = true :=
  index_of_summary_map localPlan619 (by decide +kernel)

private def localTags619 : Array Nat :=
  #[
  3831295851486814617343983044943342565509482891107762189, 4118643150061573680077095013702205977487302930113101865, 3927078284404074089333443067244439664681028170158374959, 4501768496800599021514314222854984851154342480462938154,
  3735507572652208844839261956317559020067504554236383235, 4022860808019852593553620058094496467667267242789765160, 3831295851488200268311402654459413949165114178541649963, 4118643150061573679994018263965648440282909809492754473,
  2969248201060786996776620671488576949154333467751940143, 4501768587609235490502628131636957662945730590893211680, 393570019413597431519299554856406203188118530931244863506, 392606270067117183314319051672317644554526425519763886081,
  392420644834923818292697637852669334978736616298676555791, 4124594384861205298134344199335842000694114967898558471, 393857366621317565610534505824825266281497978540697714735, 4501768587274724312524668784513921888856005168569847821,
  393570020874764557672224512524545562416346761261428510723, 3160818821779622307883271846162133182897262176485445633, 393665806140210966834147822946974845177457168817607606306, 3262551118694780452244476197549489073086531746434514985,
  3933026686609040772808944464209787048716300134115704871, 3070987714473402947746104127051319904343724013587726378, 394138765607983077617195269434483369152138883550238867489, 393091111633985748557716427384534673245608637418737045518,
  393665782756184769539618054938280964474872366381419397154, 392995323355151140743418527789975935794922731636131495977, 4501768496800599000376152045404177440928872420400041984, 4501768587609235490502628131637032742341121174699446290,
  392606270067115802788725299406132050229735788135331008530, 392606270067117183314319051672317644555672046112544325675, 4118643150060188369397556847851211905023237117507866638, 4124594384861205298134344204256245257011415293289955375,
  4501768496800599000376152045404252409644378975506858031, 4501768587274724312524668784513996968247173627459080195, 1397220687319412970080736447297071579271171
]

private theorem localCoverage619 :
    indexedCliqueCoverage localPlan619 localIndex619 18039006321175 35113767041559 localTags619 = true := by decide +kernel

theorem localCovered619 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18039006321175 x) (upper : packedSubset x 35113767041559)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan619 localIndex619 localIndexSound619
    localCoverage619 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows619 kept (equal rfl ▸ correct) noClique

private def localKeys620 : List Nat := [18039006321207, 18039006583351, 18039039875639, 18039040137783, 18041153804855, 18041154066999, 18041187359287, 18041187621431, 18047596255799, 18047596517943, 18047629810231, 18047630072375, 18049743739447, 18049744001591, 18049777293879, 18049777556023, 19138517948983, 19138518211127, 19138551503415, 19138551765559, 19140665432631, 19140665694775, 19140698987063, 19140699249207, 19147107883575, 19147108145719, 19147141438007, 19147141700151, 19149255367223, 19149255629367, 19149288921655, 19149289183799, 22437052832311, 22437053094455, 22437086386743, 22437086648887, 22439200315959, 22439200578103, 22439233870391, 22439234132535, 22445642766903, 22445643029047, 22445676321335, 22445676583479, 22447790250551, 22447790512695, 22447823804983, 22447824067127, 23536564460087, 23536564722231, 23536598014519, 23536598276663, 23538711943735, 23538712205879, 23538745498167, 23538745760311, 23545154394679, 23545154656823, 23545187949111, 23545188211255, 23547301878327, 23547302140471, 23547335432759, 23547335694903]

private def localRows620 : List LiftReceipt := [liftRows216[16]'(by decide), liftRows217[16]'(by decide), liftRows217[0]'(by decide), liftRows218[0]'(by decide), liftRows216[24]'(by decide), liftRows217[24]'(by decide), liftRows217[8]'(by decide), liftRows218[8]'(by decide), liftRows216[20]'(by decide), liftRows217[20]'(by decide), liftRows217[4]'(by decide), liftRows218[4]'(by decide), liftRows216[28]'(by decide), liftRows217[28]'(by decide), liftRows217[12]'(by decide), liftRows218[12]'(by decide), liftRows216[18]'(by decide), liftRows217[18]'(by decide), liftRows217[2]'(by decide), liftRows218[2]'(by decide), liftRows216[26]'(by decide), liftRows217[26]'(by decide), liftRows217[10]'(by decide), liftRows218[10]'(by decide), liftRows216[22]'(by decide), liftRows217[22]'(by decide), liftRows217[6]'(by decide), liftRows218[6]'(by decide), liftRows216[30]'(by decide), liftRows217[30]'(by decide), liftRows217[14]'(by decide), liftRows218[14]'(by decide), liftRows216[17]'(by decide), liftRows217[17]'(by decide), liftRows217[1]'(by decide), liftRows218[1]'(by decide), liftRows216[25]'(by decide), liftRows217[25]'(by decide), liftRows217[9]'(by decide), liftRows218[9]'(by decide), liftRows216[21]'(by decide), liftRows217[21]'(by decide), liftRows217[5]'(by decide), liftRows218[5]'(by decide), liftRows216[29]'(by decide), liftRows217[29]'(by decide), liftRows217[13]'(by decide), liftRows218[13]'(by decide), liftRows216[19]'(by decide), liftRows217[19]'(by decide), liftRows217[3]'(by decide), liftRows218[3]'(by decide), liftRows216[27]'(by decide), liftRows217[27]'(by decide), liftRows217[11]'(by decide), liftRows218[11]'(by decide), liftRows216[23]'(by decide), liftRows217[23]'(by decide), liftRows217[7]'(by decide), liftRows218[7]'(by decide), liftRows216[31]'(by decide), liftRows217[31]'(by decide), liftRows217[15]'(by decide), liftRows218[15]'(by decide)]

private theorem alignedRows620 :
    localRows620.map (fun row => row.record.core) = localKeys620 := by rfl

private def localPlan620 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[34]'(by decide), batch1[0]'(by decide), batch1[33]'(by decide), batch1[52]'(by decide), batch3[22]'(by decide), batch6[59]'(by decide),
  batch10[2]'(by decide), batch17[44]'(by decide), batch21[25]'(by decide), batch21[45]'(by decide), batch24[62]'(by decide), batch27[31]'(by decide),
  batch33[52]'(by decide), batch34[7]'(by decide), batch35[4]'(by decide), batch36[27]'(by decide), batch38[61]'(by decide), batch78[52]'(by decide)
]
  ears := #[]
  accepted := localKeys620.contains
  exactCore := true

private def localIndex620 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17901558983223, 3, [0, 1, 4, 9], 35⟩, ⟨17901559499319, 2, [0, 3, 4, 5, 9], 26⟩, ⟨17901575756311, 3, [0, 3, 4, 6], 29⟩,
  ⟨17901659640343, 3, [0, 6, 8, 9], 30⟩, ⟨17905853946391, 3, [0, 3, 7, 9], 41⟩, ⟨17918738844215, 3, [0, 3, 6, 7], 25⟩, ⟨17918739108375, 3, [0, 4, 7, 9], 31⟩, ⟨18039065039383, 3, [0, 3, 4, 6], 30⟩, ⟨18451314788919, 2, [0, 1, 4, 8, 9], 18⟩,
  ⟨20100582494743, 2, [0, 1, 4, 8, 9], 16⟩, ⟨20100590619159, 3, [0, 6, 8, 9], 20⟩, ⟨20102729714199, 2, [0, 1, 4, 6, 7], 16⟩, ⟨21200102244887, 3, [6, 8, 9], 27⟩, ⟨26697651999287, 3, [0, 8, 9], 24⟩, ⟨20100590621207, 3, [4, 6, 8, 9], 31⟩
]

private theorem localIndexSound620 : checkSeedIndex localPlan620 localIndex620 = true :=
  index_of_summary_map localPlan620 (by decide +kernel)

private def localTags620 : Array Nat :=
  #[
  3831295851486814617343983044943342565509482891107762189, 4118643150061572999496784281249674512512264356460363817, 3927078284404074089312673721351557418658769518275330095, 4501768496800599021503929549909752681632662419283836970,
  3735507572652208844839261005577190997255942698382856194, 4022860807975250082309458049012959602472753032919056424, 3831295851488199928018651060572091538810264260162027563, 4118643150061573339706459046168650130833027807685771305,
  2969248201038486251572897593029763504638506090769809455, 4501768587564634000105566885353886226400433867881250848, 393378457470944593921607700073273018075092216630871920656, 392510489095813064920389288062182286767175646892859199489,
  392420641911875941800212373278076925720431058202856591377, 4124591461857930636328507791966176568128075656033472519, 393665801755706054841423491445344742545722535841606139951, 4501768587252423567326138161372386170583356807063867403,
  393378456009130746157925352036412410103291393604240412674, 3160818821779622307883271846162133182897262176485445633, 393474239813097818734128698066950953897770175970549366818, 3262551118650178281267104218813886171566196449769816105,
  3933023763583465365804577354470423383613274867200688167, 3070987714473402267170985612229160808072829088872202282, 393851422694070722435405978604077295790086547669524807713, 393091108710937870704101695126185992282165420337494822924,
  393474219352074896101415151059343808283008473838884683810, 392995323355106538572451540404957402585552945479544340521, 4501768496800599000376152045404177440928872420400041984, 4501768587564634000105566885353961268901773354314960912,
  392510489095811684735077902716935155905759616931604467728, 392510489095813064920389288062182286768320704531391250475, 4118643150060188369397556847851211905023237117507735564, 4124591461857930636328507796884161935912658575656222767,
  4501768496800599000376152045404252409643816016963174447, 4501768587252423567326138161372461213080755643557285890, 1394838710750966400836492827296840425410562
]

private theorem localCoverage620 :
    indexedCliqueCoverage localPlan620 localIndex620 18039006321207 35113767041591 localTags620 = true := by decide +kernel

theorem localCovered620 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18039006321207 x) (upper : packedSubset x 35113767041591)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan620 localIndex620 localIndexSound620
    localCoverage620 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows620 kept (equal rfl ▸ correct) noClique

private def localKeys621 : List Nat := []

private def localRows621 : List LiftReceipt := []

private theorem alignedRows621 :
    localRows621.map (fun row => row.record.core) = localKeys621 := by rfl

private def localPlan621 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch24[4]'(by decide)
]
  ears := #[]
  accepted := localKeys621.contains
  exactCore := true

private def localIndex621 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨18039006317071, 3, [6, 8, 9], 32⟩
]

private theorem localIndexSound621 : checkSeedIndex localPlan621 localIndex621 = true :=
  index_of_summary_map localPlan621 (by decide +kernel)

private def localTags621 : Array Nat :=
  #[
  4096
]

private theorem localCoverage621 :
    indexedCliqueCoverage localPlan621 localIndex621 18039006321167 35113767041599 localTags621 = true := by decide +kernel

theorem localCovered621 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18039006321167 x) (upper : packedSubset x 35113767041599)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan621 localIndex621 localIndexSound621
    localCoverage621 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows621 kept (equal rfl ▸ correct) noClique

private def localKeys622 : List Nat := []

private def localRows622 : List LiftReceipt := []

private theorem alignedRows622 :
    localRows622.map (fun row => row.record.core) = localKeys622 := by rfl

private def localPlan622 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch22[48]'(by decide), batch24[8]'(by decide), batch65[58]'(by decide), batch65[59]'(by decide), batch66[23]'(by decide)
]
  ears := #[]
  accepted := localKeys622.contains
  exactCore := true

private def localIndex622 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨18038997930767, 3, [2, 4, 8], 33⟩, ⟨18039006323239, 3, [0, 3, 4, 8], 31⟩, ⟨18039006317335, 3, [0, 3, 8, 9], 45⟩, ⟨18039006317351, 3, [0, 3, 4, 9], 29⟩, ⟨17764128670503, 3, [3, 5, 7, 8], 35⟩
]

private theorem localIndexSound622 : checkSeedIndex localPlan622 localIndex622 = true :=
  index_of_summary_map localPlan622 (by decide +kernel)

private def localTags622 : Array Nat :=
  #[
  5986402096355360077472888225688973396659145793601539
]

private theorem localCoverage622 :
    indexedCliqueCoverage localPlan622 localIndex622 18039006321415 35113767041855 localTags622 = true := by decide +kernel

theorem localCovered622 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18039006321415 x) (upper : packedSubset x 35113767041855)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan622 localIndex622 localIndexSound622
    localCoverage622 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows622 kept (equal rfl ▸ correct) noClique

private def localKeys623 : List Nat := []

private def localRows623 : List LiftReceipt := []

private theorem alignedRows623 :
    localRows623.map (fun row => row.record.core) = localKeys623 := by rfl

private def localPlan623 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch6[1]'(by decide), batch65[57]'(by decide), batch65[60]'(by decide)
]
  ears := #[]
  accepted := localKeys623.contains
  exactCore := true

private def localIndex623 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901567363727, 3, [1, 4, 8, 9], 33⟩, ⟨18039006317223, 3, [0, 3, 8, 9], 43⟩, ⟨18039006319255, 3, [0, 3, 8, 9], 36⟩
]

private theorem localIndexSound623 : checkSeedIndex localPlan623 localIndex623 = true :=
  index_of_summary_map localPlan623 (by decide +kernel)

private def localTags623 : Array Nat :=
  #[
  34730069398550244880617439099859425755144
]

private theorem localCoverage623 :
    indexedCliqueCoverage localPlan623 localIndex623 18039006321287 35113767041983 localTags623 = true := by decide +kernel

theorem localCovered623 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18039006321287 x) (upper : packedSubset x 35113767041983)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan623 localIndex623 localIndexSound623
    localCoverage623 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows623 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8

namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys624 : List Nat := []

private def localRows624 : List LiftReceipt := []

private theorem alignedRows624 :
    localRows624.map (fun row => row.record.core) = localKeys624 := by rfl

private def localPlan624 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch22[36]'(by decide), batch23[58]'(by decide), batch23[59]'(by decide), batch23[60]'(by decide)
]
  ears := #[]
  accepted := localKeys624.contains
  exactCore := true

private def localIndex624 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨18038997926735, 3, [1, 2, 8, 9], 35⟩, ⟨18039006315087, 2, [1, 2, 6, 8, 9], 31⟩, ⟨18039006315095, 3, [0, 3, 8, 9], 39⟩, ⟨18039006315111, 3, [0, 3, 8, 9], 39⟩
]

private theorem localIndexSound624 : checkSeedIndex localPlan624 localIndex624 = true :=
  index_of_summary_map localPlan624 (by decide +kernel)

private def localTags624 : Array Nat :=
  #[
  478910702595435985579880497602699356772416755465715719, 392420628758092218055334898761653696294391250598725091374, 102
]

private theorem localCoverage624 :
    indexedCliqueCoverage localPlan624 localIndex624 18039006321223 35113767042047 localTags624 = true := by decide +kernel

theorem localCovered624 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18039006321223 x) (upper : packedSubset x 35113767042047)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan624 localIndex624 localIndexSound624
    localCoverage624 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows624 kept (equal rfl ▸ correct) noClique

private def localKeys625 : List Nat := []

private def localRows625 : List LiftReceipt := []

private theorem alignedRows625 :
    localRows625.map (fun row => row.record.core) = localKeys625 := by rfl

private def localPlan625 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch6[1]'(by decide), batch22[36]'(by decide), batch22[37]'(by decide), batch22[39]'(by decide), batch22[40]'(by decide), batch22[42]'(by decide),
  batch22[43]'(by decide), batch22[47]'(by decide), batch22[48]'(by decide), batch22[49]'(by decide), batch23[58]'(by decide), batch23[61]'(by decide),
  batch23[63]'(by decide), batch24[1]'(by decide), batch24[2]'(by decide), batch24[3]'(by decide), batch24[4]'(by decide), batch24[5]'(by decide)
]
  ears := #[]
  accepted := localKeys625.contains
  exactCore := true

private def localIndex625 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901567363727, 3, [1, 4, 8, 9], 33⟩, ⟨18038997926735, 3, [1, 2, 8, 9], 35⟩, ⟨18038997927455, 2, [1, 2, 4, 8, 9], 30⟩, ⟨18038997927511, 2, [0, 2, 3, 8], 30⟩, ⟨18038997927527, 2, [0, 1, 3, 8], 29⟩, ⟨18038997927703, 2, [0, 3, 4, 8, 9], 30⟩,
  ⟨18038997927719, 2, [0, 3, 4, 8, 9], 29⟩, ⟨18038997930639, 3, [2, 4, 9], 33⟩, ⟨18038997930767, 3, [2, 4, 8], 33⟩, ⟨18038997931543, 3, [2, 3, 4, 6], 32⟩, ⟨18039006315087, 2, [1, 2, 6, 8, 9], 31⟩, ⟨18039006315151, 3, [5, 6, 8], 35⟩,
  ⟨18039006315279, 3, [5, 6, 8], 35⟩, ⟨18039006316047, 3, [2, 8, 9], 30⟩, ⟨18039006316055, 2, [0, 3, 4, 6, 8], 30⟩, ⟨18039006316071, 2, [0, 3, 4, 6, 8], 29⟩, ⟨18039006317071, 3, [6, 8, 9], 32⟩, ⟨18039006319119, 3, [6, 8, 9], 32⟩
]

private theorem localIndexSound625 : checkSeedIndex localPlan625 localIndex625 = true :=
  index_of_summary_map localPlan625 (by decide +kernel)

private def localTags625 : Array Nat :=
  #[
  389130748624281389757635800681649473439596359350747147, 383128269901188070143831979011841030675753731264483341, 393378442855705212820113212134101820451027865443100393477, 478910702595439048126375162135567869036751731252789255,
  393282658961353218614262917791252113644732740851663634478, 293354161692654105662227848973316887076067783695794247, 393755640260416140853119724986758815071871146118789529604, 287354606082955585530128764159111106467425022516858889,
  4405931987586821123977608358739453338955403044720017412, 4405931987586821123977600906335505744719059390325526532, 287354697538309603014883689348121956774754353171795983, 392803758398930305352309306610920848004363504316720676868,
  383128361289638831175509678243784680784237062624055307, 6892969897974603472453558468613
]

private theorem localCoverage625 :
    indexedCliqueCoverage localPlan625 localIndex625 18039006316039 35113767043071 localTags625 = true := by decide +kernel

theorem localCovered625 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18039006316039 x) (upper : packedSubset x 35113767043071)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan625 localIndex625 localIndexSound625
    localCoverage625 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows625 kept (equal rfl ▸ correct) noClique

private def localKeys626 : List Nat := [18039006446119, 18039006446375, 18039006450215, 18039006708263, 18039006712359, 18039006970407, 18039006970663, 18043301413415, 18043301413671, 19138518073895, 19138518077991, 20238029701671, 20238029701927, 22437052957223]

private def localRows626 : List LiftReceipt := [liftRows218[16]'(by decide), liftRows218[23]'(by decide), liftRows218[27]'(by decide), liftRows218[22]'(by decide), liftRows218[29]'(by decide), liftRows218[21]'(by decide), liftRows218[26]'(by decide), liftRows218[20]'(by decide), liftRows218[25]'(by decide), liftRows218[19]'(by decide), liftRows218[28]'(by decide), liftRows218[18]'(by decide), liftRows218[24]'(by decide), liftRows218[17]'(by decide)]

private theorem alignedRows626 :
    localRows626.map (fun row => row.record.core) = localKeys626 := by rfl

private def localPlan626 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch9[16]'(by decide), batch20[18]'(by decide), batch22[36]'(by decide), batch22[47]'(by decide), batch22[48]'(by decide), batch22[57]'(by decide),
  batch23[11]'(by decide), batch23[12]'(by decide), batch23[21]'(by decide), batch23[58]'(by decide), batch23[60]'(by decide), batch23[61]'(by decide),
  batch23[63]'(by decide), batch24[7]'(by decide), batch24[8]'(by decide), batch24[13]'(by decide), batch24[14]'(by decide), batch24[32]'(by decide),
  batch24[33]'(by decide), batch24[50]'(by decide), batch25[3]'(by decide), batch25[4]'(by decide), batch26[8]'(by decide), batch26[15]'(by decide),
  batch26[16]'(by decide), batch26[32]'(by decide), batch26[53]'(by decide), batch27[16]'(by decide), batch28[23]'(by decide), batch30[20]'(by decide),
  batch30[36]'(by decide), batch31[6]'(by decide), batch33[41]'(by decide), batch36[1]'(by decide), batch36[12]'(by decide), batch40[18]'(by decide),
  batch41[1]'(by decide), batch44[45]'(by decide), batch64[61]'(by decide), batch64[62]'(by decide), batch64[63]'(by decide), batch65[24]'(by decide),
  batch66[15]'(by decide), batch66[16]'(by decide), batch66[17]'(by decide), batch66[20]'(by decide), batch66[23]'(by decide), batch66[26]'(by decide),
  batch66[27]'(by decide), batch66[28]'(by decide), batch66[32]'(by decide), batch66[34]'(by decide), batch66[59]'(by decide), batch66[63]'(by decide),
  batch67[7]'(by decide), batch70[16]'(by decide), batch70[19]'(by decide), batch70[20]'(by decide), batch70[60]'(by decide), batch71[2]'(by decide),
  batch71[7]'(by decide), batch71[52]'(by decide), batch72[12]'(by decide), batch72[16]'(by decide), batch73[53]'(by decide), batch76[63]'(by decide),
  batch77[2]'(by decide), batch77[9]'(by decide), batch77[10]'(by decide), batch77[45]'(by decide), batch83[28]'(by decide), batch83[53]'(by decide),
  batch84[62]'(by decide), batch86[61]'(by decide), batch86[63]'(by decide), batch87[3]'(by decide), batch94[32]'(by decide), batch96[11]'(by decide),
  batch96[31]'(by decide), batch97[7]'(by decide), batch97[10]'(by decide), batch97[22]'(by decide), batch97[37]'(by decide), batch97[38]'(by decide),
  batch97[39]'(by decide), batch97[45]'(by decide), batch97[48]'(by decide), batch98[4]'(by decide), batch98[6]'(by decide), batch98[9]'(by decide),
  batch98[12]'(by decide), batch98[60]'(by decide), batch99[10]'(by decide)
]
  ears := #[]
  accepted := localKeys626.contains
  exactCore := true

private def localIndex626 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626212919, 3, [0, 8, 9], 26⟩, ⟨17910157427223, 3, [0, 7, 8, 9], 28⟩, ⟨18038997926735, 3, [1, 2, 8, 9], 35⟩, ⟨18038997930639, 3, [2, 4, 9], 33⟩, ⟨18038997930767, 3, [2, 4, 8], 33⟩, ⟨18038997938711, 3, [0, 3, 4, 6], 33⟩,
  ⟨18038998057559, 2, [0, 2, 3, 5, 9], 30⟩, ⟨18038998057575, 3, [0, 3, 5], 31⟩, ⟨18038998061583, 2, [2, 4, 8, 9], 31⟩, ⟨18039006315087, 2, [1, 2, 6, 8, 9], 31⟩, ⟨18039006315111, 3, [0, 3, 8, 9], 39⟩, ⟨18039006315151, 3, [5, 6, 8], 35⟩,
  ⟨18039006315279, 3, [5, 6, 8], 35⟩, ⟨18039006323223, 3, [0, 3, 4, 8], 39⟩, ⟨18039006323239, 3, [0, 3, 4, 8], 31⟩, ⟨18039006446095, 3, [2, 5, 9], 33⟩, ⟨18039006446103, 3, [0, 3, 7, 8], 17⟩, ⟨18039014834711, 2, [0, 4, 5, 8, 9], 25⟩,
  ⟨18039014834727, 3, [0, 4, 5, 8], 30⟩, ⟨18039031611927, 3, [0, 5, 8, 9], 31⟩, ⟨18039065166359, 2, [0, 3, 6, 7, 8], 23⟩, ⟨18039065166375, 3, [0, 3, 6], 26⟩, ⟨18041145410343, 2, [0, 3, 4, 5, 9], 22⟩, ⟨18041145541143, 3, [0, 5, 7], 25⟩,
  ⟨18041145541159, 3, [0, 7, 8, 9], 27⟩, ⟨18043293155879, 3, [0, 7, 8, 9], 35⟩, ⟨17772710478375, 3, [5, 6, 7, 9], 25⟩, ⟨17781308277287, 3, [0, 3, 7, 9], 21⟩, ⟨18451323306519, 3, [0, 4, 5], 22⟩, ⟨18588762128935, 3, [1, 3, 8], 21⟩,
  ⟨19001070731831, 3, [0, 3, 5, 7], 27⟩, ⟨19001079120407, 2, [0, 3, 5, 7, 8], 17⟩, ⟨20100582359607, 3, [0, 4, 7, 8], 30⟩, ⟨20238021444135, 3, [1, 4, 8], 21⟩, ⟨20242316149287, 3, [1, 6, 7], 18⟩, ⟨26835099337255, 3, [0, 3, 8], 15⟩,
  ⟨31233137459751, 3, [0, 1, 7, 8], 17⟩, ⟨17901567493015, 3, [0, 3, 5, 9], 35⟩, ⟨18038998061719, 2, [0, 3, 4, 5, 9], 31⟩, ⟨18038998061735, 3, [0, 1, 3, 9], 43⟩, ⟨18038998061847, 3, [0, 3, 4, 9], 43⟩, ⟨18038998323735, 3, [0, 4, 5, 7], 31⟩,
  ⟨18039006446231, 3, [0, 5, 6, 9], 33⟩, ⟨18039006446247, 3, [0, 3, 8, 9], 39⟩, ⟨18039006446359, 3, [0, 3, 8, 9], 45⟩, ⟨18039006450199, 3, [0, 3, 7, 8], 29⟩, ⟨17764128670503, 3, [3, 5, 7, 8], 35⟩, ⟨18039006708247, 3, [0, 5, 8, 9], 35⟩,
  ⟨18039006839351, 3, [0, 5, 6, 9], 33⟩, ⟨17764128936487, 3, [0, 3, 4, 5], 31⟩, ⟨18039006970391, 3, [0, 5, 6, 9], 35⟩, ⟨18039007101479, 3, [0, 3, 5, 8], 43⟩, ⟨17764153709095, 3, [0, 3, 5, 6], 28⟩, ⟨17764153967143, 3, [3, 5, 6, 7], 27⟩,
  ⟨17764162093607, 3, [0, 3, 5, 6], 28⟩, ⟨18043293549095, 3, [0, 3, 5], 17⟩, ⟨18043301282327, 3, [0, 3, 8, 9], 39⟩, ⟨17768423379495, 3, [0, 3, 9], 23⟩, ⟨18047587992359, 3, [0, 1, 3, 9], 29⟩, ⟨17772710347303, 3, [3, 4, 7, 9], 33⟩,
  ⟨17772718473767, 3, [0, 3, 6, 9], 21⟩, ⟨18056186184215, 2, [0, 3, 7, 8, 9], 20⟩, ⟨18060472763175, 3, [0, 3, 5, 7], 23⟩, ⟨18060473287207, 3, [0, 7, 8, 9], 25⟩, ⟨18313875964711, 2, [0, 1, 3, 4, 5], 19⟩, ⟨19138509947431, 3, [0, 5, 7, 8], 23⟩,
  ⟨19138510078759, 3, [0, 1, 3, 5], 27⟩, ⟨19138517943079, 3, [0, 1, 3, 5], 25⟩, ⟨19138518467111, 3, [0, 1, 3, 5], 27⟩, ⟨19142804652583, 3, [0, 3, 5], 19⟩, ⟨22437045092903, 3, [0, 5, 7, 8], 19⟩, ⟨22441339404839, 3, [0, 5, 8, 9], 31⟩,
  ⟨24361189786407, 3, [0, 1, 7, 8], 21⟩, ⟨26835091079975, 3, [0, 1, 3, 8], 22⟩, ⟨26835091083815, 3, [0, 1, 3, 8], 22⟩, ⟨26560213434919, 3, [4, 5, 7, 8], 16⟩, ⟨18039006450471, 3, [0, 3, 4, 5], 33⟩, ⟨17772718473767, 3, [0, 3, 6, 7], 28⟩,
  ⟨18056178451239, 3, [0, 3, 5, 7], 23⟩, ⟨20238021706279, 3, [0, 7, 8], 26⟩, ⟨19963151798823, 3, [0, 3, 4, 8], 24⟩, ⟨21062663422503, 3, [3, 7, 8], 23⟩, ⟨22162175050535, 3, [0, 3, 7, 8], 36⟩, ⟨22162175054375, 3, [0, 3, 7, 8], 20⟩,
  ⟨22162175312423, 3, [0, 5, 7, 8], 23⟩, ⟨23261686678055, 3, [0, 3, 7, 8], 20⟩, ⟨24361198305831, 3, [1, 3, 8], 22⟩, ⟨26835099861543, 3, [0, 1, 8, 9], 17⟩, ⟨26564508008999, 3, [0, 1, 5, 8], 22⟩, ⟨27934610965031, 3, [0, 3, 8], 24⟩,
  ⟨28759244816935, 3, [1, 3, 8], 19⟩, ⟨18056186184231, 2, [0, 3, 7, 8, 9], 22⟩, ⟨20242316149287, 3, [1, 3, 6, 7], 34⟩
]

private theorem localIndexSound626 : checkSeedIndex localPlan626 localIndex626 = true :=
  index_of_summary_map localPlan626 (by decide +kernel)

private def localTags626 : Array Nat :=
  #[
  2298771080231360412176133651123203738438082632658321420, 4501768496800599000376152045404177440928872420400037913, 4118643150061597840493799477289009506271308903069978659, 3927078284404074068174837092453162544308448238738407471,
  394336280338862242905440828535784111123628886175985106986, 3927078284404074068174510350563953649944489787651133494, 3256601345819120457768386225561192377486791371280547882, 394623626175465661976176660498447890852403994259622461479,
  3735507572652208823695905100241729135252990669379473429, 397975961631853218097971900797094557696052625715126403112, 2298771080231360411963574716539052367168055002994839577, 398167525036007676331499064556100332675791111772339568665,
  1819864762099022904891655367898279202978883280469233665, 395389859239046374293890121214433680618426385305213403160, 393570066182320232073395787991129078321410100139176759326, 2969248110027757063383897408405694610333386579583897615,
  4028907041585549491751601195220232378346811779104964640, 3831295851486814638746954902420373688375413666848112683, 394432111000887519712571527747936000522905906056847294505, 3831295851486814617343983044943342565509500479269638165,
  3166796455869687897233966504146755212667784877025394729, 398454923488052703232968749520290842797348660586433937442, 287354697538322874069056504337686750294900277413285950, 395868803556222664312433974201573575574605186114729082884,
  383128361267339106839656708493243835521002485410369547, 392899540831736060736859621498860486072674646366970839045, 1819864762097640316148803026286215821652746758928142345, 4118643150060188369397556847851211903877053527262560280,
  395102609953520698308471337306133819186929985068171132975, 2490341791983227039057371892769877823027339496256245787, 400274773542785165714330470124041398077987278784582123551, 393665850075958614342786331121491175652490077386573942817,
  383128361245038021535621696944640908535418178123923461, 395964578681520233042469698071075751397871812194159427589, 383128269899792572172668561965118589211740135147900931, 392516415575558990648983682627580747069273453733526503429,
  24181357562692944322263288395481993117704
]

private theorem localCoverage626 :
    indexedCliqueCoverage localPlan626 localIndex626 18039006446087 35113767171071 localTags626 = true := by decide +kernel

theorem localCovered626 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18039006446087 x) (upper : packedSubset x 35113767171071)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan626 localIndex626 localIndexSound626
    localCoverage626 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows626 kept (equal rfl ▸ correct) noClique

private def localKeys627 : List Nat := []

private def localRows627 : List LiftReceipt := []

private theorem alignedRows627 :
    localRows627.map (fun row => row.record.core) = localKeys627 := by rfl

private def localPlan627 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch6[1]'(by decide), batch6[23]'(by decide), batch22[36]'(by decide), batch23[11]'(by decide), batch23[12]'(by decide), batch23[20]'(by decide),
  batch23[60]'(by decide), batch24[7]'(by decide), batch24[8]'(by decide), batch24[33]'(by decide), batch25[4]'(by decide), batch26[16]'(by decide),
  batch27[16]'(by decide), batch30[20]'(by decide), batch44[45]'(by decide), batch64[57]'(by decide), batch64[58]'(by decide), batch64[59]'(by decide),
  batch64[61]'(by decide), batch65[23]'(by decide), batch65[31]'(by decide), batch66[15]'(by decide), batch66[18]'(by decide), batch66[19]'(by decide),
  batch66[58]'(by decide), batch70[6]'(by decide), batch76[61]'(by decide), batch79[21]'(by decide), batch94[31]'(by decide), batch94[33]'(by decide),
  batch96[11]'(by decide), batch97[38]'(by decide), batch98[60]'(by decide), batch99[3]'(by decide)
]
  ears := #[]
  accepted := localKeys627.contains
  exactCore := true

private def localIndex627 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901567363727, 3, [1, 4, 8, 9], 33⟩, ⟨17901567494671, 3, [1, 4, 8, 9], 33⟩, ⟨18038997926735, 3, [1, 2, 8, 9], 35⟩, ⟨18038998057559, 2, [0, 2, 3, 5, 9], 30⟩, ⟨18038998057575, 3, [0, 3, 5], 31⟩, ⟨18038998059535, 2, [4, 5, 8, 9], 31⟩,
  ⟨18039006315111, 3, [0, 3, 8, 9], 39⟩, ⟨18039006323223, 3, [0, 3, 4, 8], 39⟩, ⟨18039006323239, 3, [0, 3, 4, 8], 31⟩, ⟨18039014834727, 3, [0, 4, 5, 8], 30⟩, ⟨18039065166375, 3, [0, 3, 6], 26⟩, ⟨18041145541159, 3, [0, 7, 8, 9], 27⟩,
  ⟨17781308277287, 3, [0, 3, 7, 9], 21⟩, ⟨18588762128935, 3, [1, 3, 8], 21⟩, ⟨17901567493015, 3, [0, 3, 5, 9], 35⟩, ⟨18038998059687, 3, [0, 3, 4, 9], 43⟩, ⟨18038998059799, 3, [0, 3, 5, 9], 49⟩, ⟨18038998059815, 3, [0, 3, 4, 9], 33⟩,
  ⟨18038998061719, 2, [0, 3, 4, 5, 9], 31⟩, ⟨18038998321703, 3, [0, 4, 5, 7], 31⟩, ⟨18038998452775, 3, [0, 3, 5, 9], 49⟩, ⟨18039006446231, 3, [0, 5, 6, 9], 33⟩, ⟨18039006448151, 3, [0, 3, 8, 9], 29⟩, ⟨18039006448167, 3, [0, 3, 4, 9], 17⟩,
  ⟨17764153707047, 3, [0, 3, 6, 9], 32⟩, ⟨18043292895783, 3, [0, 7, 8, 9], 35⟩, ⟨19001070733863, 3, [0, 3, 6], 19⟩, ⟨19963143408167, 2, [0, 3, 4, 8, 9], 17⟩, ⟨17764128541239, 3, [0, 3, 8, 9], 35⟩, ⟨18039006452247, 3, [0, 3, 8, 9], 35⟩,
  ⟨17772718473767, 3, [0, 3, 6, 7], 28⟩, ⟨22162175054375, 3, [0, 3, 7, 8], 20⟩, ⟨18056186184231, 2, [0, 3, 7, 8, 9], 22⟩, ⟨19001070733863, 3, [0, 3, 4, 9], 33⟩
]

private theorem localIndexSound627 : checkSeedIndex localPlan627 localIndex627 = true :=
  index_of_summary_map localPlan627 (by decide +kernel)

private def localTags627 : Array Nat :=
  #[
  2298771080231360412176133651123203738438082632658321420, 394815189578682115871833282104907153476134058666193715225, 484902951009163409303757207951986548689847727231340557, 392420649219427351120755182337222929806915001562044956685,
  4405931987586821145204036096736455833259549902118256648, 392420630219616156131436347588480064727795967449279369231, 4405931987586821123977925033696560426974594525116497923, 1245219856140357006088092652932830794008862665369391110,
  3927078284404074068174510350563953649944489787382759442, 394623602790279824570079598147959985391493822927133409322, 393857365159793614582362770432621054649733426564952231945, 766258003220477275097902251488277853269145888632606725,
  392893611518679078370293479064849892428226383984153853955, 149164623758649992556564264037360792317404796555267
]

private theorem localCoverage627 :
    indexedCliqueCoverage localPlan627 localIndex627 18039006448135 35113767173119 localTags627 = true := by decide +kernel

theorem localCovered627 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18039006448135 x) (upper : packedSubset x 35113767173119)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan627 localIndex627 localIndexSound627
    localCoverage627 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows627 kept (equal rfl ▸ correct) noClique

private def localKeys628 : List Nat := []

private def localRows628 : List LiftReceipt := []

private theorem alignedRows628 :
    localRows628.map (fun row => row.record.core) = localKeys628 := by rfl

private def localPlan628 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch6[23]'(by decide), batch22[36]'(by decide), batch22[39]'(by decide), batch22[40]'(by decide), batch22[42]'(by decide), batch22[43]'(by decide),
  batch22[49]'(by decide), batch23[18]'(by decide), batch23[19]'(by decide), batch23[20]'(by decide), batch23[21]'(by decide), batch23[58]'(by decide),
  batch23[61]'(by decide), batch23[63]'(by decide), batch24[13]'(by decide)
]
  ears := #[]
  accepted := localKeys628.contains
  exactCore := true

private def localIndex628 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901567494671, 3, [1, 4, 8, 9], 33⟩, ⟨18038997926735, 3, [1, 2, 8, 9], 35⟩, ⟨18038997927511, 2, [0, 2, 3, 8], 30⟩, ⟨18038997927527, 2, [0, 1, 3, 8], 29⟩, ⟨18038997927703, 2, [0, 3, 4, 8, 9], 30⟩, ⟨18038997927719, 2, [0, 3, 4, 8, 9], 29⟩,
  ⟨18038997931543, 3, [2, 3, 4, 6], 32⟩, ⟨18038998058519, 2, [0, 3, 4, 9], 30⟩, ⟨18038998058535, 3, [3, 4, 7], 32⟩, ⟨18038998059535, 2, [4, 5, 8, 9], 31⟩, ⟨18038998061583, 2, [2, 4, 8, 9], 31⟩, ⟨18039006315087, 2, [1, 2, 6, 8, 9], 31⟩,
  ⟨18039006315151, 3, [5, 6, 8], 35⟩, ⟨18039006315279, 3, [5, 6, 8], 35⟩, ⟨18039006446095, 3, [2, 5, 9], 33⟩
]

private theorem localIndexSound628 : checkSeedIndex localPlan628 localIndex628 = true :=
  index_of_summary_map localPlan628 (by decide +kernel)

private def localTags628 : Array Nat :=
  #[
  393665788692665443133258299855345164677708847467647991819, 4405931987586821123977925905207556991255178609565106179, 766258092557262200061389713850762569369452727643869192, 392606268604766724209351289472626975560724049109704769539,
  574789686031513844779712312550735463251426489986519042, 478910702595439048141952369623822408979693594416250887, 393282664807448970918668713098557587382957946200503156782, 478910702594044549739854891457816220127985473411088387,
  392516411100513039198658361927333504180002946224314581038, 392995323264541816121409936391742137646150892596949749770, 478910702594044571017886942365698880520789127894077440, 676466354784520544212146651189919228760499763607502894,
  4405931987586821145250765263113674401058534541649707016, 1604894618032174927875
]

private theorem localCoverage628 :
    indexedCliqueCoverage localPlan628 localIndex628 18039006447111 35113767174143 localTags628 = true := by decide +kernel

theorem localCovered628 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18039006447111 x) (upper : packedSubset x 35113767174143)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan628 localIndex628 localIndexSound628
    localCoverage628 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows628 kept (equal rfl ▸ correct) noClique

private def localKeys629 : List Nat := [18039006380567, 22437052891671]

private def localRows629 : List LiftReceipt := [liftRows218[30]'(by decide), liftRows218[31]'(by decide)]

private theorem alignedRows629 :
    localRows629.map (fun row => row.record.core) = localKeys629 := by rfl

private def localPlan629 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch2[3]'(by decide), batch2[7]'(by decide), batch2[11]'(by decide), batch2[15]'(by decide), batch2[18]'(by decide), batch2[19]'(by decide),
  batch2[20]'(by decide), batch2[21]'(by decide), batch2[26]'(by decide), batch3[31]'(by decide), batch6[14]'(by decide), batch6[18]'(by decide),
  batch6[19]'(by decide), batch6[29]'(by decide), batch6[30]'(by decide), batch6[59]'(by decide), batch7[11]'(by decide), batch7[22]'(by decide),
  batch7[53]'(by decide), batch8[8]'(by decide), batch8[14]'(by decide), batch8[16]'(by decide), batch9[7]'(by decide), batch9[50]'(by decide),
  batch15[39]'(by decide), batch15[47]'(by decide), batch16[39]'(by decide), batch22[36]'(by decide), batch22[40]'(by decide), batch22[43]'(by decide),
  batch22[47]'(by decide), batch22[48]'(by decide), batch22[57]'(by decide), batch23[58]'(by decide), batch23[60]'(by decide), batch23[61]'(by decide),
  batch23[63]'(by decide), batch24[3]'(by decide), batch24[5]'(by decide), batch24[7]'(by decide), batch24[8]'(by decide), batch24[11]'(by decide),
  batch24[12]'(by decide), batch24[62]'(by decide), batch27[16]'(by decide), batch30[19]'(by decide), batch30[20]'(by decide), batch31[5]'(by decide),
  batch34[10]'(by decide), batch40[17]'(by decide), batch41[10]'(by decide), batch45[10]'(by decide), batch62[40]'(by decide), batch65[57]'(by decide),
  batch65[58]'(by decide), batch65[60]'(by decide), batch65[61]'(by decide), batch65[62]'(by decide), batch66[5]'(by decide), batch66[6]'(by decide),
  batch66[7]'(by decide), batch66[8]'(by decide), batch66[9]'(by decide), batch66[10]'(by decide), batch66[11]'(by decide), batch66[12]'(by decide),
  batch66[13]'(by decide), batch66[24]'(by decide), batch66[25]'(by decide), batch66[27]'(by decide), batch66[30]'(by decide), batch66[31]'(by decide),
  batch66[33]'(by decide), batch66[45]'(by decide), batch66[60]'(by decide), batch67[6]'(by decide), batch67[23]'(by decide), batch69[43]'(by decide),
  batch70[19]'(by decide), batch70[21]'(by decide), batch71[0]'(by decide), batch71[6]'(by decide), batch76[62]'(by decide), batch94[29]'(by decide),
  batch98[48]'(by decide)
]
  ears := #[]
  accepted := localKeys629.contains
  exactCore := true

private def localIndex629 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901559038671, 3, [1, 2, 5, 9], 33⟩, ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559039575, 3, [0, 4, 9], 33⟩, ⟨17901559039767, 3, [0, 3, 5], 32⟩, ⟨17901559040591, 3, [1, 4, 9], 33⟩, ⟨17901559040599, 3, [0, 2, 3, 9], 39⟩,
  ⟨17901559040655, 3, [4, 5, 9], 33⟩, ⟨17901559040783, 3, [4, 5, 9], 33⟩, ⟨17901559042647, 3, [0, 2, 3, 9], 39⟩, ⟨17901559503383, 2, [0, 3, 4, 5, 9], 26⟩, ⟨17901567427159, 3, [0, 3, 8, 9], 41⟩, ⟨17901567428119, 2, [0, 3, 4, 8, 9], 30⟩,
  ⟨17901567429135, 2, [1, 4, 8, 9], 31⟩, ⟨17901567887895, 3, [3, 5, 6, 9], 29⟩, ⟨17901567889943, 3, [0, 3, 5, 9], 33⟩, ⟨17901575756311, 3, [0, 3, 4, 6], 29⟩, ⟨17901575819799, 3, [0, 4, 8, 9], 34⟩, ⟨17901576014343, 2, [0, 1, 3, 4, 6], 25⟩,
  ⟨17901584204311, 3, [0, 4, 5, 8], 27⟩, ⟨17901592592951, 3, [0, 3, 9], 27⟩, ⟨17901592594967, 3, [0, 3, 5, 6], 28⟩, ⟨17901592597015, 3, [0, 3, 6, 9], 32⟩, ⟨17901626147383, 2, [0, 4, 5, 6, 9], 23⟩, ⟨17901634535959, 3, [3, 6, 8, 9], 25⟩,
  ⟨17903706522167, 3, [0, 5, 7, 9], 31⟩, ⟨17903706524183, 2, [0, 4, 5, 7, 9], 22⟩, ⟨17903714910743, 3, [0, 7, 9], 31⟩, ⟨18038997926735, 3, [1, 2, 8, 9], 35⟩, ⟨18038997927527, 2, [0, 1, 3, 8], 29⟩, ⟨18038997927719, 2, [0, 3, 4, 8, 9], 29⟩,
  ⟨18038997930639, 3, [2, 4, 9], 33⟩, ⟨18038997930767, 3, [2, 4, 8], 33⟩, ⟨18038997938711, 3, [0, 3, 4, 6], 33⟩, ⟨18039006315087, 2, [1, 2, 6, 8, 9], 31⟩, ⟨18039006315111, 3, [0, 3, 8, 9], 39⟩, ⟨18039006315151, 3, [5, 6, 8], 35⟩,
  ⟨18039006315279, 3, [5, 6, 8], 35⟩, ⟨18039006316071, 2, [0, 3, 4, 6, 8], 29⟩, ⟨18039006319119, 3, [6, 8, 9], 32⟩, ⟨18039006323223, 3, [0, 3, 4, 8], 39⟩, ⟨18039006323239, 3, [0, 3, 4, 8], 31⟩, ⟨18039006380559, 3, [2, 5, 9], 33⟩,
  ⟨18039006380583, 3, [0, 3, 7, 8], 17⟩, ⟨18039065039383, 3, [0, 3, 4, 6], 30⟩, ⟨17781308277287, 3, [0, 3, 7, 9], 21⟩, ⟨18588762128919, 2, [0, 2, 3, 4, 8], 18⟩, ⟨18588762128935, 3, [1, 3, 8], 21⟩, ⟨19001079054871, 3, [0, 3, 8, 9], 36⟩,
  ⟨20100590682647, 2, [0, 3, 4, 6, 8], 16⟩, ⟨26835099337239, 3, [0, 8, 9], 19⟩, ⟨17901559040919, 3, [0, 3, 4, 5], 35⟩, ⟨17901567693335, 3, [0, 4, 5, 9], 29⟩, ⟨17918747296279, 3, [0, 7, 8, 9], 29⟩, ⟨18039006317223, 3, [0, 3, 8, 9], 43⟩,
  ⟨18039006317335, 3, [0, 3, 8, 9], 45⟩, ⟨18039006319255, 3, [0, 3, 8, 9], 36⟩, ⟨18039006319271, 3, [0, 3, 8, 9], 43⟩, ⟨18039006319383, 3, [0, 3, 8, 9], 45⟩, ⟨18039006380599, 3, [0, 3, 8, 9], 23⟩, ⟨18039006380695, 3, [0, 3, 8, 9], 36⟩,
  ⟨18039006380711, 3, [0, 3, 8, 9], 45⟩, ⟨18039006380823, 3, [0, 3, 8, 9], 41⟩, ⟨18039006380839, 3, [0, 3, 8, 9], 33⟩, ⟨18039006382615, 3, [0, 3, 8, 9], 24⟩, ⟨18039006382631, 3, [0, 3, 8, 9], 35⟩, ⟨18039006384663, 3, [0, 3, 8, 9], 24⟩,
  ⟨18039006384679, 3, [0, 3, 7, 8], 29⟩, ⟨18039006642711, 3, [0, 5, 8, 9], 27⟩, ⟨18039006642727, 3, [0, 5, 7, 8], 35⟩, ⟨18039006839351, 3, [0, 5, 6, 9], 33⟩, ⟨18039006904855, 3, [0, 3, 8, 9], 27⟩, ⟨18039006904871, 3, [0, 3, 5, 9], 27⟩,
  ⟨18039007101463, 3, [0, 5, 8, 9], 43⟩, ⟨18039014769191, 2, [0, 4, 5, 8, 9], 26⟩, ⟨18039031546407, 3, [0, 5, 8, 9], 31⟩, ⟨18039039934999, 3, [0, 3, 8, 9], 36⟩, ⟨18039065100839, 2, [0, 3, 6, 7, 8], 24⟩, ⟨18041153864199, 2, [0, 5, 6, 7, 9], 23⟩,
  ⟨18043301282327, 3, [0, 3, 8, 9], 39⟩, ⟨17768423440935, 3, [0, 3, 5, 9], 39⟩, ⟨18047587926567, 3, [0, 7, 9], 21⟩, ⟨18047596315159, 3, [0, 3, 8, 9], 32⟩, ⟨19138509619751, 3, [0, 3, 7, 8], 19⟩, ⟨18039006384695, 3, [0, 3, 8, 9], 39⟩,
  ⟨18039006646791, 3, [0, 3, 7, 8], 35⟩
]

private theorem localIndexSound629 : checkSeedIndex localPlan629 localIndex629 = true :=
  index_of_summary_map localPlan629 (by decide +kernel)

private def localTags629 : Array Nat :=
  #[
  1724076484021246247956089747778181889658148044409602058, 400178945803272546494228969862482002662271444165756190739, 484949720154311867658164188097665300248931147165995054, 3831295851486814617343983044943342565509482891107762189,
  397305521140155271307548714494387565971791489879882989609, 1251196029174820564051042026897973745461635160663265361, 398933758191156640572145787287466728281311748724823883794, 287354698073546543882934841376883491494039110147313732,
  397976009770441096118026310826576421412162471986444173316, 383128361802558352874051362824395273533316289515687971, 393282704177496740885827999755138547169388056441514754053, 396156180083936766444174008519846923908383011320254369792,
  393665801846471474790625118258827225387747497237206073349, 772279480306618769340781341446943791774253260608639027, 397682660083884981052663315505461536548600547982138671107, 293377545696557120275359982619910433449275120976859191,
  395575478715194383872420262081522776744211981785211666436, 398448907854317925481842162752453592323174184563989614600, 393570023798148330653574642760141391122807655999770263557, 4405931987586821145266347065878951048116672029657661459,
  293338086289693656386601761178554529830369643386507326, 4405931987586821123977600911294595716757662248145846276, 287354697538308242030800317633243276875178471776915490, 383128269899792550894314210860695831333169566312628228,
  398353104960957570259858880539216507419792960814425440261, 478910702595439729007841335769444651621394102321090585, 393474296903139332443237458295192453734764971508012810286, 383128361334241002293073672159827872934663539049037926,
  392803799320976150617591016309154075272806039360189104133, 395862821629106738033362452144137445575817562037342834700, 383128269901196236910255310065632324489035752556531723, 395677194936526787232634446229191602487146017815196991493,
  478910702595446874615623948337593041368294410647240711, 395485619840381514402014858394492707618452537700819664942, 293389237776559023941398244338569708655199747989438535, 395862821629106738033362452149124340232983060395405410308,
  287354606082963752338090470081181021308951014441947147, 4405931987586821123977608358767258614366550841469763588, 4405931987586821123977600906335505744719059489110102044, 287354697538311644828508042725203772478600342173061157,
  393378477841292672284960805430867873477231319352443469828, 383128361334239981414819128193228517039658265769086988, 6892969898177517094417489330181
]

private theorem localCoverage629 :
    indexedCliqueCoverage localPlan629 localIndex629 18039006380551 35113767108607 localTags629 = true := by decide +kernel

theorem localCovered629 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18039006380551 x) (upper : packedSubset x 35113767108607)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan629 localIndex629 localIndexSound629
    localCoverage629 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows629 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8

namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys630 : List Nat := []

private def localRows630 : List LiftReceipt := []

private theorem alignedRows630 :
    localRows630.map (fun row => row.record.core) = localKeys630 := by rfl

private def localPlan630 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch2[7]'(by decide), batch2[11]'(by decide), batch2[19]'(by decide), batch2[26]'(by decide), batch6[14]'(by decide), batch6[18]'(by decide),
  batch6[19]'(by decide), batch7[53]'(by decide), batch8[8]'(by decide), batch8[23]'(by decide), batch9[7]'(by decide), batch9[23]'(by decide),
  batch15[39]'(by decide), batch15[59]'(by decide), batch19[61]'(by decide), batch22[36]'(by decide), batch22[40]'(by decide), batch22[43]'(by decide),
  batch23[12]'(by decide), batch23[19]'(by decide), batch23[21]'(by decide), batch23[58]'(by decide), batch23[60]'(by decide), batch23[61]'(by decide),
  batch23[63]'(by decide), batch24[3]'(by decide), batch24[7]'(by decide), batch24[8]'(by decide), batch24[11]'(by decide), batch24[12]'(by decide),
  batch24[14]'(by decide), batch24[32]'(by decide), batch24[33]'(by decide), batch25[4]'(by decide), batch26[16]'(by decide), batch27[16]'(by decide),
  batch27[61]'(by decide), batch30[20]'(by decide), batch30[43]'(by decide), batch33[47]'(by decide), batch41[10]'(by decide), batch41[61]'(by decide),
  batch44[45]'(by decide), batch62[40]'(by decide), batch64[57]'(by decide), batch64[58]'(by decide), batch64[59]'(by decide), batch64[62]'(by decide),
  batch64[63]'(by decide), batch65[15]'(by decide), batch66[5]'(by decide), batch66[6]'(by decide), batch66[7]'(by decide), batch66[9]'(by decide),
  batch66[11]'(by decide), batch66[13]'(by decide), batch66[18]'(by decide), batch66[25]'(by decide), batch66[26]'(by decide), batch66[27]'(by decide),
  batch66[32]'(by decide), batch66[60]'(by decide), batch70[19]'(by decide), batch70[21]'(by decide), batch76[62]'(by decide), batch79[23]'(by decide),
  batch94[35]'(by decide), batch94[38]'(by decide), batch96[9]'(by decide)
]
  ears := #[]
  accepted := localKeys630.contains
  exactCore := true

private def localIndex630 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559039575, 3, [0, 4, 9], 33⟩, ⟨17901559040599, 3, [0, 2, 3, 9], 39⟩, ⟨17901559042647, 3, [0, 2, 3, 9], 39⟩, ⟨17901567427159, 3, [0, 3, 8, 9], 41⟩, ⟨17901567428119, 2, [0, 3, 4, 8, 9], 30⟩,
  ⟨17901567429135, 2, [1, 4, 8, 9], 31⟩, ⟨17901584204311, 3, [0, 4, 5, 8], 27⟩, ⟨17901592592951, 3, [0, 3, 9], 27⟩, ⟨17901592723991, 3, [0, 3, 5, 9], 37⟩, ⟨17901626147383, 2, [0, 4, 5, 6, 9], 23⟩, ⟨17901626278423, 3, [4, 5, 6, 9], 35⟩,
  ⟨17903706522167, 3, [0, 5, 7, 9], 31⟩, ⟨17903706653207, 3, [0, 5, 7, 9], 25⟩, ⟨17910149104151, 3, [0, 3, 7, 9], 37⟩, ⟨18038997926735, 3, [1, 2, 8, 9], 35⟩, ⟨18038997927527, 2, [0, 1, 3, 8], 29⟩, ⟨18038997927719, 2, [0, 3, 4, 8, 9], 29⟩,
  ⟨18038998057575, 3, [0, 3, 5], 31⟩, ⟨18038998058535, 3, [3, 4, 7], 32⟩, ⟨18038998061583, 2, [2, 4, 8, 9], 31⟩, ⟨18039006315087, 2, [1, 2, 6, 8, 9], 31⟩, ⟨18039006315111, 3, [0, 3, 8, 9], 39⟩, ⟨18039006315151, 3, [5, 6, 8], 35⟩,
  ⟨18039006315279, 3, [5, 6, 8], 35⟩, ⟨18039006316071, 2, [0, 3, 4, 6, 8], 29⟩, ⟨18039006323223, 3, [0, 3, 4, 8], 39⟩, ⟨18039006323239, 3, [0, 3, 4, 8], 31⟩, ⟨18039006380559, 3, [2, 5, 9], 33⟩, ⟨18039006380583, 3, [0, 3, 7, 8], 17⟩,
  ⟨18039006446103, 3, [0, 3, 7, 8], 17⟩, ⟨18039014834711, 2, [0, 4, 5, 8, 9], 25⟩, ⟨18039014834727, 3, [0, 4, 5, 8], 30⟩, ⟨18039065166375, 3, [0, 3, 6], 26⟩, ⟨18041145541159, 3, [0, 7, 8, 9], 27⟩, ⟨17781308277287, 3, [0, 3, 7, 9], 21⟩,
  ⟨18451314983447, 3, [0, 5, 8, 9], 21⟩, ⟨18588762128935, 3, [1, 3, 8], 21⟩, ⟨19001070797335, 3, [0, 3, 5, 7], 25⟩, ⟨20100582425111, 3, [4, 7, 8], 18⟩, ⟨17901559040919, 3, [0, 3, 4, 5], 35⟩, ⟨17901559173783, 3, [0, 3, 5, 9], 33⟩,
  ⟨17901567493015, 3, [0, 3, 5, 9], 35⟩, ⟨17918747296279, 3, [0, 7, 8, 9], 29⟩, ⟨18038998059687, 3, [0, 3, 4, 9], 43⟩, ⟨18038998059799, 3, [0, 3, 5, 9], 49⟩, ⟨18038998059815, 3, [0, 3, 4, 9], 33⟩, ⟨18038998061735, 3, [0, 1, 3, 9], 43⟩,
  ⟨18038998061847, 3, [0, 3, 4, 9], 43⟩, ⟨18038998123287, 3, [0, 3, 5, 9], 41⟩, ⟨18039006380599, 3, [0, 3, 8, 9], 23⟩, ⟨18039006380695, 3, [0, 3, 8, 9], 36⟩, ⟨18039006380711, 3, [0, 3, 8, 9], 45⟩, ⟨18039006380839, 3, [0, 3, 8, 9], 33⟩,
  ⟨18039006382631, 3, [0, 3, 8, 9], 35⟩, ⟨18039006384679, 3, [0, 3, 7, 8], 29⟩, ⟨18039006448151, 3, [0, 3, 8, 9], 29⟩, ⟨18039006642727, 3, [0, 5, 7, 8], 35⟩, ⟨18039006708247, 3, [0, 5, 8, 9], 35⟩, ⟨18039006839351, 3, [0, 5, 6, 9], 33⟩,
  ⟨18039006970391, 3, [0, 5, 6, 9], 35⟩, ⟨18039031546407, 3, [0, 5, 8, 9], 31⟩, ⟨18043301282327, 3, [0, 3, 8, 9], 39⟩, ⟨17768423440935, 3, [0, 3, 5, 9], 39⟩, ⟨19138509619751, 3, [0, 3, 7, 8], 19⟩, ⟨20238021247527, 3, [4, 7, 8], 18⟩,
  ⟨18039006515735, 3, [0, 3, 8, 9], 35⟩, ⟨18039006904871, 3, [0, 3, 7, 8], 33⟩, ⟨18047587926567, 3, [0, 3, 9], 27⟩
]

private theorem localIndexSound630 : checkSeedIndex localPlan630 localIndex630 = true :=
  index_of_summary_map localPlan630 (by decide +kernel)

private def localTags630 : Array Nat :=
  #[
  1724076484021246247956089747778181889658148044409602058, 395096566551946144941661064838286964880002840467894435859, 397784458149377376101259955790342274124084368430304596033, 3256601254607680139049144342970379946981235082668609563,
  393378454548968536127458721625453906935836944919018602535, 2969248110027757063383897408405769800430088531061706761, 293370238589791727164233737490211510354167563528831008, 397299536198668508838073402487063248683773282972760080388,
  287354606082959669110650443681936945377871870939303987, 392324876926435912378519014423919087102756273736462434308, 670475569723404233838317174812008973602510945368150031, 394240560749511865698395144026582044115717097703872856072,
  4405931987586821123977926459857888212612300986118307843, 766258092735681092597654162703122684184002907072958511, 394426107059544967228651827280422639620958092188849537027, 1149475514056929213831888617256548059878975776383504384,
  397682619162017542110784349524785558714021604841136521222, 772242942498071109867588036612281851424255292122730554, 396533288428235564408894553333618068393903003994232717315, 293338085018540631316981693018651223676565060541878312,
  394426107059544967228651501811134657395835898457475055620, 478910702594044549739530051049343538605260086264074242, 772269248635503389990250070062401575755251356424929326, 393947202203024376960414844072125073340169246031019769859,
  293360007520797807968022599518825469401566947415887877, 393851421231720258906767121675964171784353714099368296452, 392803777398451590654047243253881508877311766675601035268, 478910702594044571075002287052251608534337731155922964,
  676482431324836012731180566126176386644749737744990254, 383128269899824558777463998697771299128590025797861384, 383128269899792550894309531554942007233885288876867589, 392899537999429930749060065542674241639909887817825517573,
  4405931987586821145235188610249153828997477675137433608, 392899533614902718011152780308478132250665584111395344401, 51042869400528638936963894542682785316867
]

private theorem localCoverage630 :
    indexedCliqueCoverage localPlan630 localIndex630 18039006511623 35113767239679 localTags630 = true := by decide +kernel

theorem localCovered630 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18039006511623 x) (upper : packedSubset x 35113767239679)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan630 localIndex630 localIndexSound630
    localCoverage630 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows630 kept (equal rfl ▸ correct) noClique

private def localKeys631 : List Nat := []

private def localRows631 : List LiftReceipt := []

private theorem alignedRows631 :
    localRows631.map (fun row => row.record.core) = localKeys631 := by rfl

private def localPlan631 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch1[6]'(by decide), batch6[1]'(by decide), batch9[14]'(by decide), batch22[36]'(by decide), batch22[39]'(by decide), batch22[40]'(by decide),
  batch22[42]'(by decide), batch22[43]'(by decide), batch22[47]'(by decide), batch22[48]'(by decide), batch22[49]'(by decide), batch22[59]'(by decide),
  batch22[60]'(by decide), batch22[61]'(by decide), batch22[62]'(by decide), batch22[63]'(by decide), batch23[0]'(by decide), batch23[1]'(by decide),
  batch23[2]'(by decide), batch23[3]'(by decide), batch23[7]'(by decide), batch23[36]'(by decide), batch23[46]'(by decide), batch23[58]'(by decide),
  batch23[61]'(by decide), batch24[4]'(by decide), batch24[5]'(by decide), batch24[6]'(by decide), batch24[7]'(by decide), batch24[9]'(by decide),
  batch24[10]'(by decide), batch24[15]'(by decide), batch24[30]'(by decide), batch24[48]'(by decide), batch25[1]'(by decide), batch26[13]'(by decide),
  batch26[29]'(by decide), batch26[49]'(by decide), batch27[10]'(by decide), batch30[14]'(by decide), batch32[59]'(by decide), batch35[61]'(by decide),
  batch38[10]'(by decide), batch41[27]'(by decide), batch41[30]'(by decide), batch44[35]'(by decide), batch45[25]'(by decide), batch64[44]'(by decide),
  batch65[25]'(by decide), batch65[63]'(by decide), batch66[0]'(by decide), batch66[1]'(by decide), batch66[2]'(by decide), batch66[3]'(by decide),
  batch66[4]'(by decide), batch66[29]'(by decide), batch66[44]'(by decide), batch67[5]'(by decide), batch69[42]'(by decide), batch94[27]'(by decide),
  batch94[28]'(by decide), batch94[36]'(by decide)
]
  ears := #[]
  accepted := localKeys631.contains
  exactCore := true

private def localIndex631 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨18039006315023, 3, [2, 3, 8], 26⟩, ⟨17901567363727, 3, [1, 4, 8, 9], 33⟩, ⟨17901626114583, 3, [9], 29⟩, ⟨18038997926735, 3, [1, 2, 8, 9], 35⟩, ⟨18038997927511, 2, [0, 2, 3, 8], 30⟩, ⟨18038997927527, 2, [0, 1, 3, 8], 29⟩,
  ⟨18038997927703, 2, [0, 3, 4, 8, 9], 30⟩, ⟨18038997927719, 2, [0, 3, 4, 8, 9], 29⟩, ⟨18038997930639, 3, [2, 4, 9], 33⟩, ⟨18038997930767, 3, [2, 4, 8], 33⟩, ⟨18038997931543, 3, [2, 3, 4, 6], 32⟩, ⟨18038997959199, 2, [1, 2, 5, 8, 9], 30⟩,
  ⟨18038997959215, 2, [1, 2, 5, 8, 9], 29⟩, ⟨18038997959255, 2, [0, 3, 5, 8, 9], 30⟩, ⟨18038997959271, 2, [0, 3, 5, 8, 9], 29⟩, ⟨18038997959439, 3, [1, 2, 5], 35⟩, ⟨18038997959447, 2, [0, 2, 3, 5, 9], 30⟩, ⟨18038997959463, 3, [0, 1, 3, 7], 35⟩,
  ⟨18038997960215, 2, [2, 4, 8, 9], 30⟩, ⟨18038997960231, 2, [1, 4, 8, 9], 29⟩, ⟨18038997967399, 2, [0, 4, 5, 9], 28⟩, ⟨18038998221351, 3, [0, 5, 7, 8], 28⟩, ⟨18038998483495, 2, [0, 1, 3, 5, 7], 26⟩, ⟨18039006315087, 2, [1, 2, 6, 8, 9], 31⟩,
  ⟨18039006315151, 3, [5, 6, 8], 35⟩, ⟨18039006317071, 3, [6, 8, 9], 32⟩, ⟨18039006319119, 3, [6, 8, 9], 32⟩, ⟨18039006323215, 2, [1, 2, 6, 8, 9], 28⟩, ⟨18039006323223, 3, [0, 3, 4, 8], 39⟩, ⟨18039006347799, 3, [0, 5, 8, 9], 22⟩,
  ⟨18039006347815, 3, [0, 3, 7, 8], 15⟩, ⟨18039006577167, 3, [4, 8, 9], 30⟩, ⟨18039014736423, 2, [1, 4, 5, 9], 25⟩, ⟨18039031513639, 2, [0, 3, 5, 8, 9], 24⟩, ⟨17764187161127, 3, [9], 29⟩, ⟨18041145442855, 2, [0, 5, 7, 9], 22⟩,
  ⟨18043292926503, 2, [0, 1, 3, 5, 7], 21⟩, ⟨18047587893799, 3, [0, 7, 9], 23⟩, ⟨17781299921447, 3, [0, 5, 7, 9], 21⟩, ⟨18588753773095, 3, [1, 7, 8], 23⟩, ⟨19138509586983, 2, [0, 3, 5, 7, 8], 17⟩, ⟨19963143307815, 3, [1, 3, 8], 19⟩,
  ⟨22437044470311, 3, [0, 5, 7, 8], 19⟩, ⟨17901559007895, 2, [0, 2, 3, 5, 9], 31⟩, ⟨17901559009943, 3, [0, 3, 5, 9], 33⟩, ⟨17901567394455, 3, [0, 3, 5, 9], 33⟩, ⟨17901567918615, 3, [0, 5, 8, 9], 39⟩, ⟨18038997959335, 2, [0, 1, 3, 5, 9], 30⟩,
  ⟨18038998221335, 3, [0, 5, 7, 8], 28⟩, ⟨17764128440887, 3, [0, 5, 8, 9], 27⟩, ⟨18039006348815, 3, [2, 8, 9], 32⟩, ⟨18039006349847, 3, [0, 3, 8, 9], 34⟩, ⟨18039006349863, 3, [0, 3, 8, 9], 31⟩, ⟨18039006351895, 3, [0, 3, 8, 9], 34⟩,
  ⟨18039006351911, 3, [0, 3, 7, 8], 27⟩, ⟨18039006839311, 2, [2, 5, 6, 8, 9], 27⟩, ⟨18039023124999, 3, [2, 6, 8], 26⟩, ⟨18039031513623, 2, [0, 3, 5, 8, 9], 25⟩, ⟨18041145442839, 2, [0, 5, 7, 9], 23⟩, ⟨18039006317071, 3, [4, 6, 8], 37⟩,
  ⟨18039006319119, 3, [4, 6, 8], 37⟩, ⟨18039006609959, 3, [0, 5, 7, 8], 31⟩
]

private theorem localIndexSound631 : checkSeedIndex localPlan631 localIndex631 = true :=
  index_of_summary_map localPlan631 (by decide +kernel)

private def localTags631 : Array Nat :=
  #[
  1724076484021246247956089747778181889658148044409602058, 4022860717232131899340382847367440085295850725666455571, 395389884175763348152446918065248493405096991541961560094, 395096551936617556435847393106522100404603139991073525782,
  394432097755068601796498033404136982704277518825883308090, 393474255980604267663945972972002420550262019153064103997, 478910702594044571049041674269365127299398778493276171, 676475124061957555400426402258905706229909506355036206,
  4405931987586821145323458290656247828781435940164009992, 6806468979471708379614467508098806624869830578102145038, 394432105062576788451012301325110592814544125987803037702, 772247326356251623630313869346803732508525750207647805,
  393947202203024376960414842883749784249677986729541500931, 293362930791680731591492642709992594490171733815791632, 393659859289112022799472328297555876266373106167269621764, 397299536198668508838073402482090860435460130222351257613,
  383128269901189091048048878780902181621125015175499827, 393761582817685003871818735985979450342585620590138097669, 478910702595443471849068895202566311835329242971242503, 394527826203546134072693563019075424201980209555726794798,
  293415545698065892370654650403939283274599491537600583, 396820631342147918569836419041067896122763207802928562180, 394527826203546134072693563019075424200828396741093494827, 4405931987586821123977925112936812347009031000083922947,
  478910702594044549739530051049343538591766673410035726, 772256095143064754238847650655808213740841002178117678, 392989392489983196423940877259400008650326861852470149123, 293362930590970962263414745989999959664869594348064774,
  392797830547374960316645758094783827184564335472864985092, 393282682254972180922284226699865980497192622651283542020, 478910702594044571049040881975650726459876551306711100, 676475123838946700591450961458913889757351457647165486,
  383128269899824558793040968488240112262758187407704072, 383128269899792550894309531554942062574398937737592837, 393761568202445623110804247717715767066933059696230006789, 4405931987586821145328650983661639856829727550086512648,
  394527813049830691387780523577638108289827401802669494279, 29605080284271836086728865535406649901059
]

private theorem localCoverage631 :
    indexedCliqueCoverage localPlan631 localIndex631 18039006347783 35113767075839 localTags631 = true := by decide +kernel

theorem localCovered631 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18039006347783 x) (upper : packedSubset x 35113767075839)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan631 localIndex631 localIndexSound631
    localCoverage631 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows631 kept (equal rfl ▸ correct) noClique

private def localKeys632 : List Nat := []

private def localRows632 : List LiftReceipt := []

private theorem alignedRows632 :
    localRows632.map (fun row => row.record.core) = localKeys632 := by rfl

private def localPlan632 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch6[23]'(by decide), batch9[14]'(by decide), batch22[36]'(by decide), batch22[39]'(by decide), batch22[40]'(by decide), batch22[42]'(by decide),
  batch22[43]'(by decide), batch22[61]'(by decide), batch22[62]'(by decide), batch22[63]'(by decide), batch23[0]'(by decide), batch23[1]'(by decide),
  batch23[2]'(by decide), batch23[3]'(by decide), batch23[7]'(by decide), batch23[20]'(by decide), batch23[21]'(by decide), batch23[46]'(by decide),
  batch23[58]'(by decide), batch23[61]'(by decide), batch24[7]'(by decide), batch24[13]'(by decide), batch24[30]'(by decide), batch24[32]'(by decide),
  batch24[48]'(by decide), batch24[50]'(by decide), batch25[1]'(by decide), batch26[13]'(by decide), batch26[15]'(by decide), batch26[29]'(by decide),
  batch26[49]'(by decide), batch27[10]'(by decide), batch30[14]'(by decide), batch41[27]'(by decide), batch41[30]'(by decide), batch44[35]'(by decide),
  batch45[25]'(by decide), batch64[44]'(by decide), batch65[4]'(by decide), batch65[9]'(by decide), batch65[10]'(by decide), batch65[11]'(by decide),
  batch66[21]'(by decide), batch66[22]'(by decide), batch66[26]'(by decide), batch94[34]'(by decide), batch94[36]'(by decide)
]
  ears := #[]
  accepted := localKeys632.contains
  exactCore := true

private def localIndex632 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901567494671, 3, [1, 4, 8, 9], 33⟩, ⟨17901626114583, 3, [9], 29⟩, ⟨18038997926735, 3, [1, 2, 8, 9], 35⟩, ⟨18038997927511, 2, [0, 2, 3, 8], 30⟩, ⟨18038997927527, 2, [0, 1, 3, 8], 29⟩, ⟨18038997927703, 2, [0, 3, 4, 8, 9], 30⟩,
  ⟨18038997927719, 2, [0, 3, 4, 8, 9], 29⟩, ⟨18038997959255, 2, [0, 3, 5, 8, 9], 30⟩, ⟨18038997959271, 2, [0, 3, 5, 8, 9], 29⟩, ⟨18038997959439, 3, [1, 2, 5], 35⟩, ⟨18038997959447, 2, [0, 2, 3, 5, 9], 30⟩, ⟨18038997959463, 3, [0, 1, 3, 7], 35⟩,
  ⟨18038997960215, 2, [2, 4, 8, 9], 30⟩, ⟨18038997960231, 2, [1, 4, 8, 9], 29⟩, ⟨18038997967399, 2, [0, 4, 5, 9], 28⟩, ⟨18038998059535, 2, [4, 5, 8, 9], 31⟩, ⟨18038998061583, 2, [2, 4, 8, 9], 31⟩, ⟨18038998483495, 2, [0, 1, 3, 5, 7], 26⟩,
  ⟨18039006315087, 2, [1, 2, 6, 8, 9], 31⟩, ⟨18039006315151, 3, [5, 6, 8], 35⟩, ⟨18039006323223, 3, [0, 3, 4, 8], 39⟩, ⟨18039006446095, 3, [2, 5, 9], 33⟩, ⟨18039014736423, 2, [1, 4, 5, 9], 25⟩, ⟨18039014834711, 2, [0, 4, 5, 8, 9], 25⟩,
  ⟨18039031513639, 2, [0, 3, 5, 8, 9], 24⟩, ⟨18039031611927, 3, [0, 5, 8, 9], 31⟩, ⟨17764187161127, 3, [9], 29⟩, ⟨18041145442855, 2, [0, 5, 7, 9], 22⟩, ⟨18041145541143, 3, [0, 5, 7], 25⟩, ⟨18043292926503, 2, [0, 1, 3, 5, 7], 21⟩,
  ⟨18047587893799, 3, [0, 7, 9], 23⟩, ⟨17781299921447, 3, [0, 5, 7, 9], 21⟩, ⟨18588753773095, 3, [1, 7, 8], 23⟩, ⟨17901559007895, 2, [0, 2, 3, 5, 9], 31⟩, ⟨17901559009943, 3, [0, 3, 5, 9], 33⟩, ⟨17901567394455, 3, [0, 3, 5, 9], 33⟩,
  ⟨17901567918615, 3, [0, 5, 8, 9], 39⟩, ⟨18038997959335, 2, [0, 1, 3, 5, 9], 30⟩, ⟨18038998090295, 3, [0, 5, 7, 8], 36⟩, ⟨18038998092311, 3, [0, 3, 7, 8], 36⟩, ⟨18038998092327, 3, [0, 3, 7, 8], 31⟩, ⟨18038998094359, 3, [0, 3, 7, 8], 39⟩,
  ⟨18039006478871, 3, [0, 5, 8, 9], 23⟩, ⟨18039006478887, 3, [0, 5, 7, 8], 19⟩, ⟨18039006708247, 3, [0, 5, 8, 9], 35⟩, ⟨18039006482983, 3, [0, 3, 7, 8], 31⟩, ⟨18039006609959, 3, [0, 5, 7, 8], 31⟩
]

private theorem localIndexSound632 : checkSeedIndex localPlan632 localIndex632 = true :=
  index_of_summary_map localPlan632 (by decide +kernel)

private def localTags632 : Array Nat :=
  #[
  1724076484021246247956089747778181889658148044409602058, 395294101743156907017959580933746974176242150467484254227, 1724076483108312575418594684701545937762845643570483230, 396539260215672365188735195779626774308221193040973791251,
  287354697471409068857087908908506256972498930617421844, 393282670562959082275060881075352453183619954523773403140, 383128361468046153913991534564063590977975667061624841, 392995323264541816121409936391742213112934118697311535109,
  393857400327154476063597945215260087255371847535352549394, 4405931987586821123977925588302160599795980452694851587, 766258092490362006191153151208145160570335228892155941, 393085173461287314477588273314758304473258386567528185859,
  1149475513967727594094541652424771453487385108822495239, 383128361066643629542335287520365974170718859071782918, 395485670901996368112426878217721614437650192746685530117, 383128269899792572177858719629415608753945988898689039,
  392516417037016026489489539584982508478138666661685624837, 766258001078234398084693528398008634739614613147680776, 478910702595440749725133250961270872989870565221466115, 393761607663658853401138957911452245456103834264898568238,
  383128361401143918318399665139456436160030582543679590, 392995323264541816121409936391742213352741791655535706117, 393564078317807904745824931603411981800389453354067431439, 383128269901187049296731216196450640551931435961094156,
  393186880913096976712818418755708031950648912683960500229, 478910702595441770385310529643275576033611185398480903, 394048906731786163043442091304827268236542391887732146222, 393474235428570593044161510856150772847446846852297982023,
  478910702594044571017887021595070320604741350612733967, 676475123816645615110553417378914708107562363812380718, 4405931987586821145281919123494254806913669742343684104, 2748592750662296735748
]

private theorem localCoverage632 :
    indexedCliqueCoverage localPlan632 localIndex632 18039006478855 35113767206911 localTags632 = true := by decide +kernel

theorem localCovered632 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18039006478855 x) (upper : packedSubset x 35113767206911)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan632 localIndex632 localIndexSound632
    localCoverage632 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows632 kept (equal rfl ▸ correct) noClique

private def localKeys633 : List Nat := []

private def localRows633 : List LiftReceipt := []

private theorem alignedRows633 :
    localRows633.map (fun row => row.record.core) = localKeys633 := by rfl

private def localPlan633 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch2[7]'(by decide), batch2[11]'(by decide), batch2[19]'(by decide), batch2[26]'(by decide), batch6[14]'(by decide), batch6[18]'(by decide),
  batch6[19]'(by decide), batch7[53]'(by decide), batch8[17]'(by decide), batch9[14]'(by decide), batch15[52]'(by decide), batch22[36]'(by decide),
  batch22[40]'(by decide), batch22[43]'(by decide), batch22[62]'(by decide), batch22[63]'(by decide), batch23[0]'(by decide), batch23[1]'(by decide),
  batch23[3]'(by decide), batch23[7]'(by decide), batch23[46]'(by decide), batch23[58]'(by decide), batch23[61]'(by decide), batch24[7]'(by decide),
  batch24[9]'(by decide), batch24[11]'(by decide), batch24[30]'(by decide), batch24[48]'(by decide), batch25[1]'(by decide), batch26[13]'(by decide),
  batch41[27]'(by decide), batch41[30]'(by decide), batch44[34]'(by decide), batch44[35]'(by decide), batch44[36]'(by decide), batch45[12]'(by decide),
  batch45[25]'(by decide), batch58[50]'(by decide), batch64[44]'(by decide), batch66[1]'(by decide), batch66[2]'(by decide), batch66[3]'(by decide),
  batch66[11]'(by decide), batch66[14]'(by decide), batch66[25]'(by decide), batch94[28]'(by decide), batch94[30]'(by decide)
]
  ears := #[]
  accepted := localKeys633.contains
  exactCore := true

private def localIndex633 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559039575, 3, [0, 4, 9], 33⟩, ⟨17901559040599, 3, [0, 2, 3, 9], 39⟩, ⟨17901559042647, 3, [0, 2, 3, 9], 39⟩, ⟨17901567427159, 3, [0, 3, 8, 9], 41⟩, ⟨17901567428119, 2, [0, 3, 4, 8, 9], 30⟩,
  ⟨17901567429135, 2, [1, 4, 8, 9], 31⟩, ⟨17901584204311, 3, [0, 4, 5, 8], 27⟩, ⟨17901592625687, 2, [0, 2, 3, 5, 9], 24⟩, ⟨17901626114583, 3, [9], 29⟩, ⟨17903706554903, 3, [0, 5, 7, 9], 31⟩, ⟨18038997926735, 3, [1, 2, 8, 9], 35⟩,
  ⟨18038997927527, 2, [0, 1, 3, 8], 29⟩, ⟨18038997927719, 2, [0, 3, 4, 8, 9], 29⟩, ⟨18038997959271, 2, [0, 3, 5, 8, 9], 29⟩, ⟨18038997959439, 3, [1, 2, 5], 35⟩, ⟨18038997959447, 2, [0, 2, 3, 5, 9], 30⟩, ⟨18038997959463, 3, [0, 1, 3, 7], 35⟩,
  ⟨18038997960231, 2, [1, 4, 8, 9], 29⟩, ⟨18038997967399, 2, [0, 4, 5, 9], 28⟩, ⟨18038998483495, 2, [0, 1, 3, 5, 7], 26⟩, ⟨18039006315087, 2, [1, 2, 6, 8, 9], 31⟩, ⟨18039006315151, 3, [5, 6, 8], 35⟩, ⟨18039006323223, 3, [0, 3, 4, 8], 39⟩,
  ⟨18039006347799, 3, [0, 5, 8, 9], 22⟩, ⟨18039006380559, 3, [2, 5, 9], 33⟩, ⟨18039014736423, 2, [1, 4, 5, 9], 25⟩, ⟨18039031513639, 2, [0, 3, 5, 8, 9], 24⟩, ⟨17764187161127, 3, [9], 29⟩, ⟨18041145442855, 2, [0, 5, 7, 9], 22⟩,
  ⟨17901559007895, 2, [0, 2, 3, 5, 9], 31⟩, ⟨17901559009943, 3, [0, 3, 5, 9], 33⟩, ⟨17901567459895, 3, [0, 5, 8, 9], 36⟩, ⟨17901567394455, 3, [0, 3, 5, 9], 33⟩, ⟨17901567460111, 3, [1, 5, 8, 9], 46⟩, ⟨17901567722007, 3, [0, 5, 8, 9], 31⟩,
  ⟨17901567918615, 3, [0, 5, 8, 9], 39⟩, ⟨17905862361623, 3, [0, 5, 9], 26⟩, ⟨18038997959335, 2, [0, 1, 3, 5, 9], 30⟩, ⟨18039006349847, 3, [0, 3, 8, 9], 34⟩, ⟨18039006349863, 3, [0, 3, 8, 9], 31⟩, ⟨18039006351895, 3, [0, 3, 8, 9], 34⟩,
  ⟨18039006382631, 3, [0, 3, 8, 9], 35⟩, ⟨18039006413351, 3, [0, 5, 7, 8], 23⟩, ⟨18039006642727, 3, [0, 5, 7, 8], 35⟩, ⟨18039006319119, 3, [4, 6, 8], 37⟩, ⟨18038998028839, 3, [0, 3, 7, 8], 36⟩
]

private theorem localIndexSound633 : checkSeedIndex localPlan633 localIndex633 = true :=
  index_of_summary_map localPlan633 (by decide +kernel)

private def localTags633 : Array Nat :=
  #[
  1245219856140357006088092652932830793992238075059240977, 394240502289446362593955101952930871087349937471740903442, 394617648541710107564793540593869159972748940515596242988, 383128361624159877441087024927605859406606279488704549,
  395485672363498005443329796421406447264615365720505450501, 383128269899792572209012976156853215028842303185948694, 393378435548375432127186866100809942800258580038518964229, 766258001078234398115847071871983612635472585539387400,
  393947202203024376960414844230624920196266137858554986499, 383128361557257301640689035409374413915062365668184080, 393659859289112022799472328292608951849404112149379153925, 383128269901187729835504207606003543273194566203019267,
  383128269899792550894309531518674251092190478755299333, 392899554075947941388992165783207401519032674272485965829, 4405931987586821145235190590968932721260907693007372296, 392899533614858116520755719062195060814120287388384104465,
  4405931987586821123977925350605583854147053601444593667, 396341726485627328301599435590121917195715042607624228878, 383128269901186028506746590334731011249658129260351527, 4405931987586821123977600906451638071718262164417282053,
  287354697404503430453403720674868951294070952978157582, 766258001078214300136311081155308342771241792215252996, 393564078317807904745825257473793821054346492363852218371, 383128361557248454195303153838627813604659213110284293,
  393468297346503786692177534914215163201448673517182517253, 383128269901187729835504049149678514744519379115118593, 478910702594044549739530051120745905405533355514920965, 772256095120766050734518553145053275714429800563212334,
  393564078317807904745825257236109333511553479583220367363, 9679895195368967194680491703343686802113211066730287109, 173921973086311527337782877953056302379562388619272
]

private theorem localCoverage633 :
    indexedCliqueCoverage localPlan633 localIndex633 18039006413319 35113767272447 localTags633 = true := by decide +kernel

theorem localCovered633 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18039006413319 x) (upper : packedSubset x 35113767272447)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan633 localIndex633 localIndexSound633
    localCoverage633 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows633 kept (equal rfl ▸ correct) noClique

private def localKeys634 : List Nat := []

private def localRows634 : List LiftReceipt := []

private theorem alignedRows634 :
    localRows634.map (fun row => row.record.core) = localKeys634 := by rfl

private def localPlan634 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  
]
  ears := #[]
  accepted := localKeys634.contains
  exactCore := true

private def localIndex634 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound634 : checkSeedIndex localPlan634 localIndex634 = true :=
  index_of_summary_map localPlan634 (by decide +kernel)

private def localTags634 : Array Nat :=
  #[
  45
]

private theorem localCoverage634 :
    indexedCliqueCoverage localPlan634 localIndex634 18039002120711 35113763078143 localTags634 = true := by decide +kernel

theorem localCovered634 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18039002120711 x) (upper : packedSubset x 35113763078143)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan634 localIndex634 localIndexSound634
    localCoverage634 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows634 kept (equal rfl ▸ correct) noClique

private def localKeys635 : List Nat := [18039010509351, 18039010771495, 18039027286567, 18039044063783, 18039044325927, 18041157992999, 18041158255143, 18041191547431, 18041191809575, 18047600443943, 18047600706087, 18047633998375, 18047634260519, 18049747927591, 18049748189735, 18049781482023, 18049781744167, 19138522137127, 19138522399271, 19138555691559, 19138555953703, 19140669620775, 19140669882919, 19140703175207, 19140703437351, 19147112071719, 19147112333863, 19147145626151, 19147145888295, 19149259555367, 19149259817511, 19149293109799, 19149293371943, 22437057020455, 22437057282599, 22437090574887, 22437090837031, 22439204504103, 22439204766247, 22439238058535, 22439238320679, 22445646955047, 22445647217191, 22445680509479, 22445680771623, 22447794438695, 22447794700839, 22447827993127, 22447828255271, 23536568648231, 23536568910375, 23536602202663, 23536602464807, 23538716131879, 23538716394023, 23538749686311, 23538749948455, 23545158582823, 23545158844967, 23545192137255, 23545192399399, 23547306066471, 23547306328615, 23547339620903, 23547339883047]

private def localRows635 : List LiftReceipt := [liftRows219[0]'(by decide), liftRows220[1]'(by decide), liftRows220[0]'(by decide), liftRows219[16]'(by decide), liftRows220[17]'(by decide), liftRows219[8]'(by decide), liftRows220[9]'(by decide), liftRows219[24]'(by decide), liftRows220[25]'(by decide), liftRows219[4]'(by decide), liftRows220[5]'(by decide), liftRows219[20]'(by decide), liftRows220[21]'(by decide), liftRows219[12]'(by decide), liftRows220[13]'(by decide), liftRows219[28]'(by decide), liftRows220[29]'(by decide), liftRows219[2]'(by decide), liftRows220[3]'(by decide), liftRows219[18]'(by decide), liftRows220[19]'(by decide), liftRows219[10]'(by decide), liftRows220[11]'(by decide), liftRows219[26]'(by decide), liftRows220[27]'(by decide), liftRows219[6]'(by decide), liftRows220[7]'(by decide), liftRows219[22]'(by decide), liftRows220[23]'(by decide), liftRows219[14]'(by decide), liftRows220[15]'(by decide), liftRows219[30]'(by decide), liftRows220[31]'(by decide), liftRows219[1]'(by decide), liftRows220[2]'(by decide), liftRows219[17]'(by decide), liftRows220[18]'(by decide), liftRows219[9]'(by decide), liftRows220[10]'(by decide), liftRows219[25]'(by decide), liftRows220[26]'(by decide), liftRows219[5]'(by decide), liftRows220[6]'(by decide), liftRows219[21]'(by decide), liftRows220[22]'(by decide), liftRows219[13]'(by decide), liftRows220[14]'(by decide), liftRows219[29]'(by decide), liftRows220[30]'(by decide), liftRows219[3]'(by decide), liftRows220[4]'(by decide), liftRows219[19]'(by decide), liftRows220[20]'(by decide), liftRows219[11]'(by decide), liftRows220[12]'(by decide), liftRows219[27]'(by decide), liftRows220[28]'(by decide), liftRows219[7]'(by decide), liftRows220[8]'(by decide), liftRows219[23]'(by decide), liftRows220[24]'(by decide), liftRows219[15]'(by decide), liftRows220[16]'(by decide), liftRows219[31]'(by decide), liftRows221[0]'(by decide)]

private theorem alignedRows635 :
    localRows635.map (fun row => row.record.core) = localKeys635 := by rfl

private def localPlan635 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch24[8]'(by decide), batch25[5]'(by decide), batch26[32]'(by decide), batch26[36]'(by decide), batch27[16]'(by decide), batch27[20]'(by decide),
  batch30[20]'(by decide), batch36[1]'(by decide), batch36[5]'(by decide), batch36[10]'(by decide), batch38[14]'(by decide), batch40[18]'(by decide),
  batch40[25]'(by decide), batch40[29]'(by decide), batch41[1]'(by decide), batch66[34]'(by decide), batch66[39]'(by decide), batch67[8]'(by decide),
  batch67[12]'(by decide), batch67[24]'(by decide), batch69[48]'(by decide), batch70[23]'(by decide), batch72[2]'(by decide), batch74[42]'(by decide),
  batch74[44]'(by decide), batch77[14]'(by decide), batch79[30]'(by decide), batch87[12]'(by decide), batch94[55]'(by decide), batch94[57]'(by decide),
  batch96[13]'(by decide), batch96[48]'(by decide), batch98[5]'(by decide), batch98[9]'(by decide), batch99[18]'(by decide)
]
  ears := #[]
  accepted := localKeys635.contains
  exactCore := true

private def localIndex635 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨18039006323239, 3, [0, 3, 4, 8], 31⟩, ⟨17764187390503, 2, [0, 2, 4, 5, 6], 23⟩, ⟨18043293155879, 3, [0, 7, 8, 9], 35⟩, ⟨18043309670951, 3, [5, 6, 9], 24⟩, ⟨17781308277287, 3, [0, 3, 7, 9], 21⟩, ⟨17781333443111, 3, [5, 7, 8, 9], 25⟩,
  ⟨18588762128935, 3, [1, 3, 8], 21⟩, ⟨20238021444135, 3, [1, 4, 8], 21⟩, ⟨19963176829479, 3, [0, 1, 8, 9], 18⟩, ⟨20240168665639, 3, [0, 4, 9], 19⟩, ⟨22437061214759, 3, [1, 4, 8], 17⟩, ⟨26835099337255, 3, [0, 3, 8], 15⟩,
  ⟨26562360525351, 3, [0, 4, 8], 17⟩, ⟨26568802976295, 2, [0, 1, 6, 8, 9], 14⟩, ⟨31233137459751, 3, [0, 1, 7, 8], 17⟩, ⟨18039007101479, 3, [0, 3, 5, 8], 43⟩, ⟨18039002645031, 3, [0, 5, 6, 9], 25⟩, ⟨18039040393767, 3, [0, 3, 5, 8], 35⟩,
  ⟨18039056646695, 3, [0, 3, 6, 8], 31⟩, ⟨18039069229607, 3, [0, 6, 8, 9], 25⟩, ⟨18041170575911, 3, [0, 6, 7, 8], 25⟩, ⟨18043297088039, 3, [0, 3, 8, 9], 39⟩, ⟨18056181989927, 2, [0, 3, 7, 8, 9], 20⟩, ⟨18590901486119, 3, [1, 4, 7], 22⟩,
  ⟨18590934778407, 3, [1, 6, 9], 22⟩, ⟨18863656813095, 3, [0, 6, 8], 24⟩, ⟨19963155857959, 3, [0, 6, 8, 9], 29⟩, ⟨26835124765223, 3, [0, 5, 8], 19⟩, ⟨18039023354407, 3, [0, 4, 5, 8], 35⟩, ⟨18039023616551, 3, [0, 5, 6, 8], 42⟩,
  ⟨18047604638247, 3, [0, 4, 8], 26⟩, ⟨18322466030119, 3, [0, 4, 7], 22⟩, ⟨26835132891687, 3, [0, 3, 6, 8], 30⟩, ⟨27934610965031, 3, [0, 3, 8], 24⟩, ⟨18588762128935, 3, [0, 3, 8], 26⟩
]

private theorem localIndexSound635 : checkSeedIndex localPlan635 localIndex635 = true :=
  index_of_summary_map localPlan635 (by decide +kernel)

private def localTags635 : Array Nat :=
  #[
  3256601254607680139049144342970379946981235082671292421, 3933044224873996940827800396809972659226368730223607847, 3735507663350724516595327652522076088315620655859695658, 4022860808265158749043255387033906772434515549668048936,
  3160818912901853520611552879978135366291313344996376619, 393186891053178915249554065997186800750195461776092889122, 3262545272532124210903946572146578320845095865963642921, 3933019379323861570279660390254443278406723811408347175,
  394144714010522546673572809601554801613396370618734805034, 395383918234935226344499803392841985623900820978087690266, 395383918234936616738282196366243020388842937490164613163, 4124587077353018643619753180911678419279034156134567962,
  394815169026850559492467920214077371801701939777997963311, 4501768496800599000376152045404177440928889969903472646, 4501768587921445923282056855618532705928418516909363212, 393564079780156983325199266298100993469498625956538617888,
  393564079780158367253616687773671222429183210124261392427, 3735507572652208823695905100241804602036480613878861850, 395198279848983205180533045010742404847218238347343888424, 2394559359067365127746827594597536638105071814729535491,
  66472062776593830119339572690706877089728936879432073242, 395479699206240735132211959976378378176193434642092589099, 4124587077353018643619753180911678419279034156134567943, 392995330572072316473167383119336379646154686988800557103,
  4501768496800599000376152045404177440928889888300208134, 4501768587943746668480587478760068386340993660971847692, 393564079780156983325199266298100993469503411031141453857, 393564079780158367253616687773671222429177862099703889963,
  3831295851486814617343983044943417681798097696860868615, 4118643150061570957859698021062777039092640036277583913, 3927078284404074089297096434627887012447987097325469743, 4501768496800599021472776640268331372772289195035787306,
  3735507572652208844813299283624207685141713654666432525, 4022860807841449354224310440500141573973305534255267880, 3831295851488198907233857305481324293492278880040321067, 4118643150061570957787005865043289194038796055734779945,
  393761600355349218764896002935523578531848393370180059183, 4096
]

private theorem localCoverage635 :
    indexedCliqueCoverage localPlan635 localIndex635 18039010509319 35113771229735 localTags635 = true := by decide +kernel

theorem localCovered635 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18039010509319 x) (upper : packedSubset x 35113771229735)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan635 localIndex635 localIndexSound635
    localCoverage635 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows635 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8

namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys636 : List Nat := [18039010509367, 18039010771511, 18039044063799, 18039044325943, 18041157993015, 18041158255159, 18041191547447, 18041191809591, 18047600443959, 18047600706103, 18047633998391, 18047634260535, 18049747927607, 18049748189751, 18049781482039, 18049781744183, 19138522137143, 19138522399287, 19138555691575, 19138555953719, 19140669620791, 19140669882935, 19140703175223, 19140703437367, 19147112071735, 19147112333879, 19147145626167, 19147145888311, 19149259555383, 19149259817527, 19149293109815, 19149293371959, 22437057020471, 22437057282615, 22437090574903, 22437090837047, 22439204504119, 22439204766263, 22439238058551, 22439238320695, 22445646955063, 22445647217207, 22445680509495, 22445680771639, 22447794438711, 22447794700855, 22447827993143, 22447828255287, 23536568648247, 23536568910391, 23536602202679, 23536602464823, 23538716131895, 23538716394039, 23538749686327, 23538749948471, 23545158582839, 23545158844983, 23545192137271, 23545192399415, 23547306066487, 23547306328631, 23547339620919, 23547339883063]

private def localRows636 : List LiftReceipt := [liftRows221[1]'(by decide), liftRows222[1]'(by decide), liftRows221[17]'(by decide), liftRows222[17]'(by decide), liftRows221[9]'(by decide), liftRows222[9]'(by decide), liftRows221[25]'(by decide), liftRows222[25]'(by decide), liftRows221[5]'(by decide), liftRows222[5]'(by decide), liftRows221[21]'(by decide), liftRows222[21]'(by decide), liftRows221[13]'(by decide), liftRows222[13]'(by decide), liftRows221[29]'(by decide), liftRows222[29]'(by decide), liftRows221[3]'(by decide), liftRows222[3]'(by decide), liftRows221[19]'(by decide), liftRows222[19]'(by decide), liftRows221[11]'(by decide), liftRows222[11]'(by decide), liftRows221[27]'(by decide), liftRows222[27]'(by decide), liftRows221[7]'(by decide), liftRows222[7]'(by decide), liftRows221[23]'(by decide), liftRows222[23]'(by decide), liftRows221[15]'(by decide), liftRows222[15]'(by decide), liftRows221[31]'(by decide), liftRows222[31]'(by decide), liftRows221[2]'(by decide), liftRows222[2]'(by decide), liftRows221[18]'(by decide), liftRows222[18]'(by decide), liftRows221[10]'(by decide), liftRows222[10]'(by decide), liftRows221[26]'(by decide), liftRows222[26]'(by decide), liftRows221[6]'(by decide), liftRows222[6]'(by decide), liftRows221[22]'(by decide), liftRows222[22]'(by decide), liftRows221[14]'(by decide), liftRows222[14]'(by decide), liftRows221[30]'(by decide), liftRows222[30]'(by decide), liftRows221[4]'(by decide), liftRows222[4]'(by decide), liftRows221[20]'(by decide), liftRows222[20]'(by decide), liftRows221[12]'(by decide), liftRows222[12]'(by decide), liftRows221[28]'(by decide), liftRows222[28]'(by decide), liftRows221[8]'(by decide), liftRows222[8]'(by decide), liftRows221[24]'(by decide), liftRows222[24]'(by decide), liftRows221[16]'(by decide), liftRows222[16]'(by decide), liftRows222[0]'(by decide), liftRows223[0]'(by decide)]

private theorem alignedRows636 :
    localRows636.map (fun row => row.record.core) = localKeys636 := by rfl

private def localPlan636 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[34]'(by decide), batch0[61]'(by decide), batch1[0]'(by decide), batch1[31]'(by decide), batch1[33]'(by decide), batch9[32]'(by decide),
  batch17[56]'(by decide), batch18[21]'(by decide), batch22[30]'(by decide), batch24[7]'(by decide), batch28[5]'(by decide), batch33[57]'(by decide),
  batch34[12]'(by decide), batch34[13]'(by decide), batch39[14]'(by decide), batch39[22]'(by decide), batch40[17]'(by decide), batch40[59]'(by decide),
  batch43[50]'(by decide), batch46[29]'(by decide), batch62[43]'(by decide), batch63[50]'(by decide), batch64[26]'(by decide), batch66[27]'(by decide)
]
  ears := #[]
  accepted := localKeys636.contains
  exactCore := true

private def localIndex636 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17918743036439, 3, [0, 3, 7, 9], 21⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨26699799478807, 3, [0, 4, 8], 17⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17901630276151, 3, [0, 6, 8, 9], 30⟩,
  ⟨17905854202423, 3, [0, 5, 7, 9], 39⟩, ⟨17905866523159, 3, [0, 3, 8, 9], 35⟩, ⟨17927329038871, 3, [0, 1, 5, 7], 25⟩, ⟨18039006323223, 3, [0, 3, 4, 8], 39⟩, ⟨18451318981175, 2, [0, 2, 6, 8, 9], 18⟩, ⟨20100586422839, 3, [6, 8, 9], 20⟩,
  ⟨20100590879255, 2, [0, 1, 4, 6], 16⟩, ⟨20100594811415, 3, [0, 6, 8, 9], 29⟩, ⟨26697656189495, 3, [6, 8, 9], 17⟩, ⟨26697656451607, 3, [0, 4, 5, 8], 20⟩, ⟨26835099337239, 3, [0, 8, 9], 19⟩, ⟨31095698506295, 3, [0, 1, 7, 8], 22⟩,
  ⟨17901563953719, 3, [0, 5, 8, 9], 39⟩, ⟨17901580206647, 3, [4, 8, 9], 28⟩, ⟨17918747492887, 3, [0, 5, 7, 9], 23⟩, ⟨17920894714391, 3, [0, 7, 8, 9], 31⟩, ⟨17927337165335, 3, [0, 7, 8, 9], 39⟩, ⟨18039006839351, 3, [0, 5, 6, 9], 33⟩
]

private theorem localIndexSound636 : checkSeedIndex localPlan636 localIndex636 = true :=
  index_of_summary_map localPlan636 (by decide +kernel)

private def localTags636 : Array Nat :=
  #[
  3256601254607680139049144342970379946981235082671226885, 3933022302349436977284027579221969457774086671867314215, 3735507663283823642051319172429625401091475016006697002, 4022860807930644508523993751453819495596791578592084008,
  3160818912589649212935496731889798915389696436671021099, 393378458841793700680413801518593106814623108323133030434, 3262570118149162497524143322636712301598196183618682921, 3933022302126429525298720555524987132404227121368006695,
  392803759951219671905731837589608525797441012000369606698, 393659860751461101378846662987297887792329739465631137818, 393851422694070722435405978604077295791231323893209694251, 4124573923838282665493489347748183972731857244152008715,
  393570003246382288816878768749627437694807762806442819631, 4501768496800599000376152045404177440928889909773733898, 4501768587564634000105566885353961250455029280605409296, 392702051038419920842372696095328944553712240792559226897,
  392702051038421301708248815282453002343022543268767268907, 2969248110027757063384222323314220281154367997904293901, 4501768587520032509708505639070814789855137144869290016, 393282670653611625799150099866967094653446980856955211791,
  392702051038421301708248815282453002341877204146668572692, 393091107249436229289810373871225090895551735950247268363, 4124590000356293305425589588281343851845056000100929542, 393474238351596181403220587566407586353858643286186459183,
  4501768587297025057723199407655457607128653530077073418, 393282672114867954932869180344585246811823155007338582020, 4022860717232131899340382847367440085295868210745577480, 393755641722765219432494381902354473806648178830581104683,
  4118643150060188369397556852765570513793468440148639787, 4124573923838282665493489352666169119155493819950301231, 3927078284404074068174510355485565777886230223775858735, 4501768496800599021498738283017330539444179813723209770,
  4022860717232131899340704914773299567464144577726451727, 392702051038419920842373018400403500573158872309457420331, 5999555967909386442062323728938333022584069713494059
]

private theorem localCoverage636 :
    indexedCliqueCoverage localPlan636 localIndex636 18039010509335 35113771229751 localTags636 = true := by decide +kernel

theorem localCovered636 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18039010509335 x) (upper : packedSubset x 35113771229751)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan636 localIndex636 localIndexSound636
    localCoverage636 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows636 kept (equal rfl ▸ correct) noClique

private def localKeys637 : List Nat := []

private def localRows637 : List LiftReceipt := []

private theorem alignedRows637 :
    localRows637.map (fun row => row.record.core) = localKeys637 := by rfl

private def localPlan637 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch1[6]'(by decide), batch6[43]'(by decide), batch6[45]'(by decide), batch6[46]'(by decide), batch23[56]'(by decide), batch23[57]'(by decide)
]
  ears := #[]
  accepted := localKeys637.contains
  exactCore := true

private def localIndex637 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨18039006315023, 3, [2, 3, 8], 26⟩, ⟨17901571564047, 2, [0, 1, 3, 4, 8], 28⟩, ⟨17901571817999, 3, [4, 8, 9], 28⟩, ⟨17901572080143, 2, [1, 5, 6, 8, 9], 26⟩, ⟨18039006315039, 2, [0, 1, 2, 8, 9], 30⟩, ⟨18039006315055, 2, [1, 2, 3, 4, 8], 29⟩
]

private theorem localIndexSound637 : checkSeedIndex localPlan637 localIndex637 = true :=
  index_of_summary_map localPlan637 (by decide +kernel)

private def localTags637 : Array Nat :=
  #[
  5992248169806919274352983602556941150662813104275460
]

private theorem localCoverage637 :
    indexedCliqueCoverage localPlan637 localIndex637 18039010509327 35113771229759 localTags637 = true := by decide +kernel

theorem localCovered637 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18039010509327 x) (upper : packedSubset x 35113771229759)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan637 localIndex637 localIndexSound637
    localCoverage637 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows637 kept (equal rfl ▸ correct) noClique

private def localKeys638 : List Nat := [18039010509607, 18039044064039, 22437057020711]

private def localRows638 : List LiftReceipt := [liftRows223[1]'(by decide), liftRows223[3]'(by decide), liftRows223[2]'(by decide)]

private theorem alignedRows638 :
    localRows638.map (fun row => row.record.core) = localKeys638 := by rfl

private def localPlan638 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch4[34]'(by decide), batch23[31]'(by decide), batch23[63]'(by decide), batch24[0]'(by decide), batch24[8]'(by decide), batch25[6]'(by decide),
  batch26[8]'(by decide), batch27[16]'(by decide), batch27[20]'(by decide), batch30[20]'(by decide), batch41[1]'(by decide), batch65[56]'(by decide),
  batch66[23]'(by decide), batch66[39]'(by decide), batch67[8]'(by decide), batch67[24]'(by decide), batch70[23]'(by decide), batch77[9]'(by decide),
  batch79[30]'(by decide), batch83[34]'(by decide), batch94[37]'(by decide), batch94[50]'(by decide), batch95[0]'(by decide), batch96[12]'(by decide),
  batch98[5]'(by decide)
]
  ears := #[]
  accepted := localKeys638.contains
  exactCore := true

private def localIndex638 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901563175703, 2, [0, 3, 4, 8, 9], 28⟩, ⟨18038998188823, 2, [0, 2, 3, 5, 9], 27⟩, ⟨18039006315279, 3, [5, 6, 8], 35⟩, ⟨18039006315287, 3, [0, 3, 8, 9], 27⟩, ⟨18039006323239, 3, [0, 3, 4, 8], 31⟩, ⟨18039065559591, 3, [3, 4, 5, 6], 30⟩,
  ⟨18041145410343, 2, [0, 3, 4, 5, 9], 22⟩, ⟨17781308277287, 3, [0, 3, 7, 9], 21⟩, ⟨17781333443111, 3, [5, 7, 8, 9], 25⟩, ⟨18588762128935, 3, [1, 3, 8], 21⟩, ⟨31233137459751, 3, [0, 1, 7, 8], 17⟩, ⟨18039006315319, 3, [0, 3, 8, 9], 31⟩,
  ⟨17764128670503, 3, [3, 5, 7, 8], 35⟩, ⟨18039002645031, 3, [0, 5, 6, 9], 25⟩, ⟨18039040393767, 3, [0, 3, 5, 8], 35⟩, ⟨18039069229607, 3, [0, 6, 8, 9], 25⟩, ⟨18043297088039, 3, [0, 3, 8, 9], 39⟩, ⟨19138517943079, 3, [0, 1, 3, 5], 25⟩,
  ⟨19963155857959, 3, [0, 6, 8, 9], 29⟩, ⟨22437077992231, 3, [0, 3, 5, 8], 24⟩, ⟨18039006839575, 3, [0, 5, 6, 9], 29⟩, ⟨18039014703911, 3, [0, 1, 3, 6], 30⟩, ⟨18039106978343, 3, [0, 3, 6, 8], 40⟩, ⟨18047592055591, 3, [0, 3, 8, 9], 36⟩,
  ⟨26835132891687, 3, [0, 3, 6, 8], 30⟩
]

private theorem localIndexSound638 : checkSeedIndex localPlan638 localIndex638 = true :=
  index_of_summary_map localPlan638 (by decide +kernel)

private def localTags638 : Array Nat :=
  #[
  3065036388862362857052744223633632370145961114645823491, 393276736866244851028391462701227812031821318714959200289, 3160818821779622329099319907530305773212954225301065746, 393186898451385618256353110955962371339415274416685645858,
  393665785769773665391901625671621452046036648161445351432, 393378435548086907410096600746798354603239215371855335445, 4098
]

private theorem localCoverage638 :
    indexedCliqueCoverage localPlan638 localIndex638 18039010509575 35113771230015 localTags638 = true := by decide +kernel

theorem localCovered638 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18039010509575 x) (upper : packedSubset x 35113771230015)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan638 localIndex638 localIndexSound638
    localCoverage638 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows638 kept (equal rfl ▸ correct) noClique

private def localKeys639 : List Nat := []

private def localRows639 : List LiftReceipt := []

private theorem alignedRows639 :
    localRows639.map (fun row => row.record.core) = localKeys639 := by rfl

private def localPlan639 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch6[37]'(by decide), batch23[62]'(by decide), batch24[8]'(by decide), batch65[18]'(by decide), batch94[50]'(by decide), batch98[50]'(by decide)
]
  ears := #[]
  accepted := localKeys639.contains
  exactCore := true

private def localIndex639 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901571555983, 3, [1, 6, 8, 9], 35⟩, ⟨18039006315175, 3, [0, 3, 8, 9], 27⟩, ⟨18039006323239, 3, [0, 3, 4, 8], 31⟩, ⟨18038998188711, 2, [0, 1, 3, 5, 9], 28⟩, ⟨18039014703911, 3, [0, 1, 3, 6], 30⟩, ⟨18039002645159, 3, [0, 5, 6, 9], 29⟩
]

private theorem localIndexSound639 : checkSeedIndex localPlan639 localIndex639 = true :=
  index_of_summary_map localPlan639 (by decide +kernel)

private def localTags639 : Array Nat :=
  #[
  392707970119627389013805475030729380219181589168292429832, 324518647955470761632524505649157
]

private theorem localCoverage639 :
    indexedCliqueCoverage localPlan639 localIndex639 18039010509447 35113771230143 localTags639 = true := by decide +kernel

theorem localCovered639 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18039010509447 x) (upper : packedSubset x 35113771230143)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan639 localIndex639 localIndexSound639
    localCoverage639 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows639 kept (equal rfl ▸ correct) noClique

private def localKeys640 : List Nat := []

private def localRows640 : List LiftReceipt := []

private theorem alignedRows640 :
    localRows640.map (fun row => row.record.core) = localKeys640 := by rfl

private def localPlan640 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch22[36]'(by decide), batch23[58]'(by decide), batch23[59]'(by decide), batch23[60]'(by decide)
]
  ears := #[]
  accepted := localKeys640.contains
  exactCore := true

private def localIndex640 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨18038997926735, 3, [1, 2, 8, 9], 35⟩, ⟨18039006315087, 2, [1, 2, 6, 8, 9], 31⟩, ⟨18039006315095, 3, [0, 3, 8, 9], 39⟩, ⟨18039006315111, 3, [0, 3, 8, 9], 39⟩
]

private theorem localIndexSound640 : checkSeedIndex localPlan640 localIndex640 = true :=
  index_of_summary_map localPlan640 (by decide +kernel)

private def localTags640 : Array Nat :=
  #[
  478910702595435985579880497602699356772416755465715719, 5625253940323377519149810122798
]

private theorem localCoverage640 :
    indexedCliqueCoverage localPlan640 localIndex640 18039010509383 35113771230207 localTags640 = true := by decide +kernel

theorem localCovered640 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18039010509383 x) (upper : packedSubset x 35113771230207)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan640 localIndex640 localIndexSound640
    localCoverage640 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows640 kept (equal rfl ▸ correct) noClique

private def localKeys641 : List Nat := [18039010513447, 18039010775591, 18039044067879, 18039044330023, 18041157997095, 18041158259239, 18041191551527, 18041191813671, 18047600448039, 18047600710183, 18047634002471, 18047634264615, 18049747931687, 18049748193831, 18049781486119, 18049781748263, 19138522141223, 19138522403367, 19138555695655, 19138555957799, 19140669624871, 19140669887015, 19140703179303, 19140703441447, 19147112075815, 19147112337959, 19147145630247, 19147145892391, 19149259559463, 19149259821607, 19149293113895, 19149293376039, 22437057024551, 22437057286695, 22437090578983, 22437090841127, 22439204508199, 22439204770343, 22439238062631, 22439238324775, 22445646959143, 22445647221287, 22445680513575, 22445680775719, 22447794442791, 22447794704935, 22447827997223, 22447828259367, 23536568652327, 23536568914471, 23536602206759, 23536602468903, 23538716135975, 23538716398119, 23538749690407, 23538749952551, 23545158586919, 23545158849063, 23545192141351, 23545192403495, 23547306070567, 23547306332711, 23547339624999, 23547339887143]

private def localRows641 : List LiftReceipt := [liftRows223[4]'(by decide), liftRows224[4]'(by decide), liftRows223[20]'(by decide), liftRows224[20]'(by decide), liftRows223[12]'(by decide), liftRows224[12]'(by decide), liftRows223[28]'(by decide), liftRows224[28]'(by decide), liftRows223[8]'(by decide), liftRows224[8]'(by decide), liftRows223[24]'(by decide), liftRows224[24]'(by decide), liftRows223[16]'(by decide), liftRows224[16]'(by decide), liftRows224[0]'(by decide), liftRows225[0]'(by decide), liftRows223[6]'(by decide), liftRows224[6]'(by decide), liftRows223[22]'(by decide), liftRows224[22]'(by decide), liftRows223[14]'(by decide), liftRows224[14]'(by decide), liftRows223[30]'(by decide), liftRows224[30]'(by decide), liftRows223[10]'(by decide), liftRows224[10]'(by decide), liftRows223[26]'(by decide), liftRows224[26]'(by decide), liftRows223[18]'(by decide), liftRows224[18]'(by decide), liftRows224[2]'(by decide), liftRows225[2]'(by decide), liftRows223[5]'(by decide), liftRows224[5]'(by decide), liftRows223[21]'(by decide), liftRows224[21]'(by decide), liftRows223[13]'(by decide), liftRows224[13]'(by decide), liftRows223[29]'(by decide), liftRows224[29]'(by decide), liftRows223[9]'(by decide), liftRows224[9]'(by decide), liftRows223[25]'(by decide), liftRows224[25]'(by decide), liftRows223[17]'(by decide), liftRows224[17]'(by decide), liftRows224[1]'(by decide), liftRows225[1]'(by decide), liftRows223[7]'(by decide), liftRows224[7]'(by decide), liftRows223[23]'(by decide), liftRows224[23]'(by decide), liftRows223[15]'(by decide), liftRows224[15]'(by decide), liftRows223[31]'(by decide), liftRows224[31]'(by decide), liftRows223[11]'(by decide), liftRows224[11]'(by decide), liftRows223[27]'(by decide), liftRows224[27]'(by decide), liftRows223[19]'(by decide), liftRows224[19]'(by decide), liftRows224[3]'(by decide), liftRows225[3]'(by decide)]

private theorem alignedRows641 :
    localRows641.map (fun row => row.record.core) = localKeys641 := by rfl

private def localPlan641 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch24[8]'(by decide), batch25[5]'(by decide), batch26[32]'(by decide), batch27[16]'(by decide), batch27[20]'(by decide), batch30[20]'(by decide),
  batch36[1]'(by decide), batch36[10]'(by decide), batch40[25]'(by decide), batch40[29]'(by decide), batch41[1]'(by decide), batch66[28]'(by decide),
  batch67[22]'(by decide), batch70[20]'(by decide), batch70[23]'(by decide), batch72[2]'(by decide), batch74[40]'(by decide), batch79[30]'(by decide),
  batch87[10]'(by decide), batch88[5]'(by decide), batch94[48]'(by decide), batch96[48]'(by decide), batch98[3]'(by decide), batch99[17]'(by decide),
  batch99[18]'(by decide)
]
  ears := #[]
  accepted := localKeys641.contains
  exactCore := true

private def localIndex641 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨18039006323239, 3, [0, 3, 4, 8], 31⟩, ⟨17764187390503, 2, [0, 2, 4, 5, 6], 23⟩, ⟨18043293155879, 3, [0, 7, 8, 9], 35⟩, ⟨17781308277287, 3, [0, 3, 7, 9], 21⟩, ⟨17781333443111, 3, [5, 7, 8, 9], 25⟩, ⟨18588762128935, 3, [1, 3, 8], 21⟩,
  ⟨20238021444135, 3, [1, 4, 8], 21⟩, ⟨20240168665639, 3, [0, 4, 9], 19⟩, ⟨26562360525351, 3, [0, 4, 8], 17⟩, ⟨26568802976295, 2, [0, 1, 6, 8, 9], 14⟩, ⟨31233137459751, 3, [0, 1, 7, 8], 17⟩, ⟨17764128936487, 3, [0, 3, 4, 5], 31⟩,
  ⟨18039073428007, 3, [0, 3, 6, 8], 26⟩, ⟨17768423379495, 3, [0, 3, 9], 23⟩, ⟨18043297088039, 3, [0, 3, 8, 9], 39⟩, ⟨18056181989927, 2, [0, 3, 7, 8, 9], 20⟩, ⟨18316023321127, 2, [0, 1, 4, 6, 9], 19⟩, ⟨19963155857959, 3, [0, 6, 8, 9], 29⟩,
  ⟨26560246600231, 3, [0, 3, 6, 8], 20⟩, ⟨27659724673575, 3, [0, 3, 8], 26⟩, ⟨18039014707751, 3, [0, 4, 6, 8], 41⟩, ⟨18322466030119, 3, [0, 4, 7], 22⟩, ⟨26835099341351, 3, [0, 3, 8], 19⟩, ⟨18313909654023, 3, [0, 6, 8], 27⟩,
  ⟨18588762128935, 3, [0, 3, 8], 26⟩
]

private theorem localIndexSound641 : checkSeedIndex localPlan641 localIndex641 = true :=
  index_of_summary_map localPlan641 (by decide +kernel)

private def localTags641 : Array Nat :=
  #[
  3256601254607680139049144342970379946981235082671292421, 3933031071270057981907414942590122996496311909790253095, 3735507663328423431067699832856076029329337713668325418, 4022860808064450681127012095001395751203792052342554664,
  3160818912723451302124151015252114557944780830295392299, 392995343725587052451267685468207199954559193959828488226, 3262561349027836827823759401026422731010304741219106857, 3933031071247757236708883289482474592787274832212918311,
  393474236980726157168107829210137133431704319707346305066, 394042984636677573593436249744085465088234424246177038362, 394042984636678959223265505824348011365934570005469265963, 4124581231346469320008080366172347554146955532404330513,
  393953134439106947686008908009131852710270198374067666991, 4501768496800599000376152045404177440928889939838636056, 4501768587609235490502628131637032797681353395828101138, 393180955894940511110609679541313416173593659743965089810,
  393180955894941893677897633333129791279777562324672380971, 2969248110027757063384221377322513006918529864667500561, 4501768587698438471296750624203100536036324036917133344, 392803758489672051857192648212037252382298970421809516566,
  393180955894941893677897633333129791278631097281192005647, 393761590124949263535494901801985658678833370667139272710, 4124600230867754621746017014075172865826193591628730370, 392899558369778022404968649433399690585647816702940282927,
  4501768587408528783715852523363136198491895337606647824, 393857365250312353635260805010039267499780210233069408265, 4022860717232131899340382847367440085295868215040282639, 394042984636677573593436571573807970984713848348679798827,
  4118643150060188369397556852767988605238681819746861099, 4124581231346469320008080371083079237886624693112864815, 3927078284404074068174510355480730111504919050668539951, 4501768496800599021467584739550609116466854041309872170,
  4022860717232131899340705073236878243144790858363768850, 393180955894940511110610002242534829393459489420207915051, 5986402297068532213643029461460054833757286665486379
]

private theorem localCoverage641 :
    indexedCliqueCoverage localPlan641 localIndex641 18039010513415 35113771233831 localTags641 = true := by decide +kernel

theorem localCovered641 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18039010513415 x) (upper : packedSubset x 35113771233831)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan641 localIndex641 localIndexSound641
    localCoverage641 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows641 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8

namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys642 : List Nat := [18039010513431, 18039010775575, 18039044067863, 18039044330007, 18041157997079, 18041158259223, 18041191551511, 18041191813655, 18047600448023, 18047600710167, 18047634002455, 18047634264599, 18049747931671, 18049748193815, 18049781486103, 18049781748247, 19138522141207, 19138522403351, 19138555695639, 19138555957783, 19140669624855, 19140669886999, 19140703179287, 19140703441431, 19147112075799, 19147112337943, 19147145630231, 19147145892375, 19149259559447, 19149259821591, 19149293113879, 19149293376023, 22437057024535, 22437057286679, 22437090578967, 22437090841111, 22439204508183, 22439204770327, 22439238062615, 22439238324759, 22445646959127, 22445647221271, 22445680513559, 22445680775703, 22447794442775, 22447794704919, 22447827997207, 22447828259351, 23536568652311, 23536568914455, 23536602206743, 23536602468887, 23538716135959, 23538716398103, 23538749690391, 23538749952535, 23545158586903, 23545158849047, 23545192141335, 23545192403479, 23547306070551, 23547306332695, 23547339624983, 23547339887127]

private def localRows642 : List LiftReceipt := [liftRows225[4]'(by decide), liftRows226[4]'(by decide), liftRows225[20]'(by decide), liftRows226[20]'(by decide), liftRows225[12]'(by decide), liftRows226[12]'(by decide), liftRows225[28]'(by decide), liftRows226[28]'(by decide), liftRows225[8]'(by decide), liftRows226[8]'(by decide), liftRows225[24]'(by decide), liftRows226[24]'(by decide), liftRows225[16]'(by decide), liftRows226[16]'(by decide), liftRows226[0]'(by decide), liftRows227[0]'(by decide), liftRows225[6]'(by decide), liftRows226[6]'(by decide), liftRows225[22]'(by decide), liftRows226[22]'(by decide), liftRows225[14]'(by decide), liftRows226[14]'(by decide), liftRows225[30]'(by decide), liftRows226[30]'(by decide), liftRows225[10]'(by decide), liftRows226[10]'(by decide), liftRows225[26]'(by decide), liftRows226[26]'(by decide), liftRows225[18]'(by decide), liftRows226[18]'(by decide), liftRows226[2]'(by decide), liftRows227[2]'(by decide), liftRows225[5]'(by decide), liftRows226[5]'(by decide), liftRows225[21]'(by decide), liftRows226[21]'(by decide), liftRows225[13]'(by decide), liftRows226[13]'(by decide), liftRows225[29]'(by decide), liftRows226[29]'(by decide), liftRows225[9]'(by decide), liftRows226[9]'(by decide), liftRows225[25]'(by decide), liftRows226[25]'(by decide), liftRows225[17]'(by decide), liftRows226[17]'(by decide), liftRows226[1]'(by decide), liftRows227[1]'(by decide), liftRows225[7]'(by decide), liftRows226[7]'(by decide), liftRows225[23]'(by decide), liftRows226[23]'(by decide), liftRows225[15]'(by decide), liftRows226[15]'(by decide), liftRows225[31]'(by decide), liftRows226[31]'(by decide), liftRows225[11]'(by decide), liftRows226[11]'(by decide), liftRows225[27]'(by decide), liftRows226[27]'(by decide), liftRows225[19]'(by decide), liftRows226[19]'(by decide), liftRows226[3]'(by decide), liftRows227[3]'(by decide)]

private theorem alignedRows642 :
    localRows642.map (fun row => row.record.core) = localKeys642 := by rfl

private def localPlan642 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[34]'(by decide), batch0[61]'(by decide), batch1[0]'(by decide), batch1[31]'(by decide), batch1[33]'(by decide), batch3[54]'(by decide),
  batch5[36]'(by decide), batch10[2]'(by decide), batch17[60]'(by decide), batch18[17]'(by decide), batch21[45]'(by decide), batch22[57]'(by decide),
  batch24[62]'(by decide), batch27[63]'(by decide), batch28[9]'(by decide), batch33[52]'(by decide), batch34[13]'(by decide), batch39[22]'(by decide),
  batch40[17]'(by decide), batch46[30]'(by decide), batch46[52]'(by decide), batch62[38]'(by decide), batch97[56]'(by decide)
]
  ears := #[]
  accepted := localKeys642.contains
  exactCore := true

private def localIndex642 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17918743036439, 3, [0, 3, 7, 9], 21⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨26699799478807, 3, [0, 4, 8], 17⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17901559763479, 2, [0, 3, 4, 5, 9], 26⟩,
  ⟨17901563695639, 3, [0, 3, 5, 9], 31⟩, ⟨17901659640343, 3, [0, 6, 8, 9], 30⟩, ⟨17905854206487, 2, [0, 4, 5, 7, 9], 21⟩, ⟨17905862332951, 3, [0, 5, 9], 25⟩, ⟨17918739108375, 3, [0, 4, 7, 9], 31⟩, ⟨18038997938711, 3, [0, 3, 4, 6], 33⟩,
  ⟨18039065039383, 3, [0, 3, 4, 6], 30⟩, ⟨18451315053079, 2, [0, 1, 4, 5, 6], 18⟩, ⟨18451318985239, 3, [0, 6, 8], 35⟩, ⟨20100582494743, 2, [0, 1, 4, 8, 9], 16⟩, ⟨20100594811415, 3, [0, 6, 8, 9], 29⟩, ⟨26697656451607, 3, [0, 4, 5, 8], 20⟩,
  ⟨26835099337239, 3, [0, 8, 9], 19⟩, ⟨17901580210711, 3, [4, 8, 9], 28⟩, ⟨17901588337175, 3, [0, 6, 8, 9], 30⟩, ⟨17918747234839, 3, [0, 7, 8, 9], 31⟩, ⟨26697664582167, 3, [0, 8, 9], 23⟩
]

private theorem localIndexSound642 : checkSeedIndex localPlan642 localIndex642 = true :=
  index_of_summary_map localPlan642 (by decide +kernel)

private def localTags642 : Array Nat :=
  #[
  3831295851486814617343983044943342565509482891107762189, 4118643150061574020354269637782134594786635791842541609, 3927078284404074089276327881029927982404400859545993263, 4501768496800599021519506598941682193047492045312819242,
  3735507572652208844849646629264000133855543318299742212, 4022860808042152998469783760298777648384922801702240296, 3831295851488204351704998081806463925733656816163684395, 4118643150061574020281577481762646749732791811299737641,
  2969248201083088422602192778037620058429644315998552111, 4501768587609235490502628131636957662945730590893211680, 393665801846403186903849869749287930228377721782313947154, 392702051038421301708248815282453002341877204146668572674,
  392516427267707273272331789043349198689917380849182511120, 4124594384861205298134344199335842000694114967898558473, 393857372467324114934146178639564597146630057168722853935, 4501768587297025057723199407655457607128653530075893774,
  393665801846090976471070439916112154972859918411614916612, 3160818821779622307883271846162133219794972452850307074, 393761584188511810225978998635085004413610239708220555298, 3262554041698055454322294932140548276876629349990268969,
  3933028148132978848910393370264317997536305745098178599, 3070989176019641769051275953105921399065189957382111274, 393947203665374840829335742214212653577437326296429494305, 393282673576616284049080283702313725906695969185093718031,
  393761565188990524924173562128021226342760087728817635362, 393091107249458533799159320104339493860914824144940040233, 4501768496800599000376152045404177440928872420400041984, 4501768587586934745304097508495497042514935411926306833,
  392702051038419920842372696095328944553712240805444259857, 392702051038421301708248815282453002343023106218720690219, 4118643150060188369397556847851211905023518596779544591, 4124592923359567967231426000572621448101266192822501423,
  4501768496800599000376152045404252428091123053511442479, 4501768587297025057723199407655532704966847537651322884, 1397560974879739961354245598186857978335236
]

private theorem localCoverage642 :
    indexedCliqueCoverage localPlan642 localIndex642 18039010513431 35113771233815 localTags642 = true := by decide +kernel

theorem localCovered642 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18039010513431 x) (upper : packedSubset x 35113771233815)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan642 localIndex642 localIndexSound642
    localCoverage642 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows642 kept (equal rfl ▸ correct) noClique

private def localKeys643 : List Nat := [18039010513463, 18039010775607, 18039044067895, 18039044330039, 18041157997111, 18041158259255, 18041191551543, 18041191813687, 18047600448055, 18047600710199, 18047634002487, 18047634264631, 18049747931703, 18049748193847, 18049781486135, 18049781748279, 19138522141239, 19138522403383, 19138555695671, 19138555957815, 19140669624887, 19140669887031, 19140703179319, 19140703441463, 19147112075831, 19147112337975, 19147145630263, 19147145892407, 19149259559479, 19149259821623, 19149293113911, 19149293376055, 22437057024567, 22437057286711, 22437090578999, 22437090841143, 22439204508215, 22439204770359, 22439238062647, 22439238324791, 22445646959159, 22445647221303, 22445680513591, 22445680775735, 22447794442807, 22447794704951, 22447827997239, 22447828259383, 23536568652343, 23536568914487, 23536602206775, 23536602468919, 23538716135991, 23538716398135, 23538749690423, 23538749952567, 23545158586935, 23545158849079, 23545192141367, 23545192403511, 23547306070583, 23547306332727, 23547339625015, 23547339887159]

private def localRows643 : List LiftReceipt := [liftRows227[4]'(by decide), liftRows228[4]'(by decide), liftRows227[20]'(by decide), liftRows228[20]'(by decide), liftRows227[12]'(by decide), liftRows228[12]'(by decide), liftRows227[28]'(by decide), liftRows228[28]'(by decide), liftRows227[8]'(by decide), liftRows228[8]'(by decide), liftRows227[24]'(by decide), liftRows228[24]'(by decide), liftRows227[16]'(by decide), liftRows228[16]'(by decide), liftRows228[0]'(by decide), liftRows229[0]'(by decide), liftRows227[6]'(by decide), liftRows228[6]'(by decide), liftRows227[22]'(by decide), liftRows228[22]'(by decide), liftRows227[14]'(by decide), liftRows228[14]'(by decide), liftRows227[30]'(by decide), liftRows228[30]'(by decide), liftRows227[10]'(by decide), liftRows228[10]'(by decide), liftRows227[26]'(by decide), liftRows228[26]'(by decide), liftRows227[18]'(by decide), liftRows228[18]'(by decide), liftRows228[2]'(by decide), liftRows229[2]'(by decide), liftRows227[5]'(by decide), liftRows228[5]'(by decide), liftRows227[21]'(by decide), liftRows228[21]'(by decide), liftRows227[13]'(by decide), liftRows228[13]'(by decide), liftRows227[29]'(by decide), liftRows228[29]'(by decide), liftRows227[9]'(by decide), liftRows228[9]'(by decide), liftRows227[25]'(by decide), liftRows228[25]'(by decide), liftRows227[17]'(by decide), liftRows228[17]'(by decide), liftRows228[1]'(by decide), liftRows229[1]'(by decide), liftRows227[7]'(by decide), liftRows228[7]'(by decide), liftRows227[23]'(by decide), liftRows228[23]'(by decide), liftRows227[15]'(by decide), liftRows228[15]'(by decide), liftRows227[31]'(by decide), liftRows228[31]'(by decide), liftRows227[11]'(by decide), liftRows228[11]'(by decide), liftRows227[27]'(by decide), liftRows228[27]'(by decide), liftRows227[19]'(by decide), liftRows228[19]'(by decide), liftRows228[3]'(by decide), liftRows229[3]'(by decide)]

private theorem alignedRows643 :
    localRows643.map (fun row => row.record.core) = localKeys643 := by rfl

private def localPlan643 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[34]'(by decide), batch1[0]'(by decide), batch1[33]'(by decide), batch3[28]'(by decide), batch9[32]'(by decide), batch17[56]'(by decide),
  batch18[17]'(by decide), batch18[21]'(by decide), batch21[45]'(by decide), batch22[57]'(by decide), batch27[34]'(by decide), batch27[63]'(by decide),
  batch28[5]'(by decide), batch33[52]'(by decide), batch33[57]'(by decide), batch34[13]'(by decide), batch38[61]'(by decide), batch46[22]'(by decide),
  batch62[38]'(by decide)
]
  ears := #[]
  accepted := localKeys643.contains
  exactCore := true

private def localIndex643 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17901559501367, 2, [0, 3, 4, 5, 9], 26⟩, ⟨17901630276151, 3, [0, 6, 8, 9], 30⟩, ⟨17905854202423, 3, [0, 5, 7, 9], 39⟩,
  ⟨17905862332951, 3, [0, 5, 9], 25⟩, ⟨17905866523159, 3, [0, 3, 8, 9], 35⟩, ⟨17918739108375, 3, [0, 4, 7, 9], 31⟩, ⟨18038997938711, 3, [0, 3, 4, 6], 33⟩, ⟨18451314790967, 3, [1, 4, 9], 21⟩, ⟨18451315053079, 2, [0, 1, 4, 5, 6], 18⟩,
  ⟨18451318981175, 2, [0, 2, 6, 8, 9], 18⟩, ⟨20100582494743, 2, [0, 1, 4, 8, 9], 16⟩, ⟨20100586422839, 3, [6, 8, 9], 20⟩, ⟨20100594811415, 3, [0, 6, 8, 9], 29⟩, ⟨26697651999287, 3, [0, 8, 9], 24⟩, ⟨17901579948599, 3, [0, 6, 8, 9], 30⟩,
  ⟨17918747234839, 3, [0, 7, 8, 9], 31⟩
]

private theorem localIndexSound643 : checkSeedIndex localPlan643 localIndex643 = true :=
  index_of_summary_map localPlan643 (by decide +kernel)

private def localTags643 : Array Nat :=
  #[
  3831295851486814617343983044943342565509482891107762189, 4118643150061573339779151202188137975886871788228575273, 3927078284404074089364596610709952106499351517198286895, 4501768496800599021509121846768287509261192915613057066,
  3735507572652208844834069501001490238090402766667845634, 4022860807997550827507988672154495320745401394425036840, 3831295851488203330847512646043423514449206667717312555, 4118643150061573679988825967107113594207635239453982761,
  2969248200904681440151269981056805447997265675976572975, 4501768587564634000105566885353886226400433867881250848, 393474238442248711975255096762469912399068387826008461328, 392510489095813064920389288062182286767175646892859199489,
  392420643373377579131115291481761758436714077858789134351, 4124591461857930636328507791966176568128075656033472518, 393761582727010172895070888134541636869698707041037582383, 4501768587252423567326138161372386170583356807063867404,
  393474238441936501542475666929294137143550584455309496322, 3160818821779622307883271846162133164453895793906487297, 393570020784401936787776094756147848221746347165685841954, 3262551118650178621549471139752349634940803881538027561,
  3933025225085102696707495558155256099896294523133231143, 3070984791470127605370341501718030203135320273336336426, 393851422694070722435405978604077295790086547669524807713, 393091108710960171449300225749327528000438068699000803341,
  393570000323379014155062547748540702606984645034021158946, 392803761412498302805439113947502077400975210521039601705, 4501768496800599000376152045404177440928872420400041984, 4501768587564634000105566885353961287348517428024512528,
  392510489095811684735077902716935155905759616931604533264, 392510489095813064920389288062182286768320986006367961131, 4118643150060188369397556847851211905022674167554314253, 4124591461857930636328507796885370861732273204830928943,
  4501768496800599000376152045404252409643816021258141743, 4501768587252423567326138161372461231527499717266837506, 1396880399761145911032579724692434837114882
]

private theorem localCoverage643 :
    indexedCliqueCoverage localPlan643 localIndex643 18039010513463 35113771233847 localTags643 = true := by decide +kernel

theorem localCovered643 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18039010513463 x) (upper : packedSubset x 35113771233847)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan643 localIndex643 localIndexSound643
    localCoverage643 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows643 kept (equal rfl ▸ correct) noClique

private def localKeys644 : List Nat := []

private def localRows644 : List LiftReceipt := []

private theorem alignedRows644 :
    localRows644.map (fun row => row.record.core) = localKeys644 := by rfl

private def localPlan644 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch24[5]'(by decide)
]
  ears := #[]
  accepted := localKeys644.contains
  exactCore := true

private def localIndex644 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨18039006319119, 3, [6, 8, 9], 32⟩
]

private theorem localIndexSound644 : checkSeedIndex localPlan644 localIndex644 = true :=
  index_of_summary_map localPlan644 (by decide +kernel)

private def localTags644 : Array Nat :=
  #[
  4096
]

private theorem localCoverage644 :
    indexedCliqueCoverage localPlan644 localIndex644 18039010513423 35113771233855 localTags644 = true := by decide +kernel

theorem localCovered644 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18039010513423 x) (upper : packedSubset x 35113771233855)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan644 localIndex644 localIndexSound644
    localCoverage644 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows644 kept (equal rfl ▸ correct) noClique

private def localKeys645 : List Nat := [18039010513703, 18039044068135, 22437057024807]

private def localRows645 : List LiftReceipt := [liftRows229[4]'(by decide), liftRows229[6]'(by decide), liftRows229[5]'(by decide)]

private theorem alignedRows645 :
    localRows645.map (fun row => row.record.core) = localKeys645 := by rfl

private def localPlan645 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch22[48]'(by decide), batch24[8]'(by decide), batch26[8]'(by decide), batch27[20]'(by decide), batch30[20]'(by decide), batch65[62]'(by decide),
  batch66[23]'(by decide), batch66[28]'(by decide), batch67[22]'(by decide), batch70[5]'(by decide), batch72[2]'(by decide), batch73[44]'(by decide),
  batch77[9]'(by decide), batch79[30]'(by decide), batch83[34]'(by decide), batch87[10]'(by decide), batch94[48]'(by decide), batch95[0]'(by decide),
  batch96[12]'(by decide), batch98[3]'(by decide)
]
  ears := #[]
  accepted := localKeys645.contains
  exactCore := true

private def localIndex645 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨18038997930767, 3, [2, 4, 8], 33⟩, ⟨18039006323239, 3, [0, 3, 4, 8], 31⟩, ⟨18041145410343, 2, [0, 3, 4, 5, 9], 22⟩, ⟨17781333443111, 3, [5, 7, 8, 9], 25⟩, ⟨18588762128935, 3, [1, 3, 8], 21⟩, ⟨18039006319383, 3, [0, 3, 8, 9], 45⟩,
  ⟨17764128670503, 3, [3, 5, 7, 8], 35⟩, ⟨17764128936487, 3, [0, 3, 4, 5], 31⟩, ⟨18039073428007, 3, [0, 3, 6, 8], 26⟩, ⟨18043292898087, 3, [0, 3, 5, 9], 25⟩, ⟨18056181989927, 2, [0, 3, 7, 8, 9], 20⟩, ⟨18313875837735, 2, [0, 1, 3, 5, 6], 19⟩,
  ⟨19138517943079, 3, [0, 1, 3, 5], 25⟩, ⟨19963155857959, 3, [0, 6, 8, 9], 29⟩, ⟨22437077992231, 3, [0, 3, 5, 8], 24⟩, ⟨26560246600231, 3, [0, 3, 6, 8], 20⟩, ⟨18039014707751, 3, [0, 4, 6, 8], 41⟩, ⟨18039106978343, 3, [0, 3, 6, 8], 40⟩,
  ⟨18047592055591, 3, [0, 3, 8, 9], 36⟩, ⟨26835099341351, 3, [0, 3, 8], 19⟩
]

private theorem localIndexSound645 : checkSeedIndex localPlan645 localIndex645 = true :=
  index_of_summary_map localPlan645 (by decide +kernel)

private def localTags645 : Array Nat :=
  #[
  3065036388862362857052744223633632370145961114645823491, 394138765607983077617195269434483369152138883550238867489, 3160818821779622329062973512599449349785712007504990221, 393378453086374162281682094923805187049059465093961941026,
  5986402163257595683449673229433778822563862821343235
]

private theorem localCoverage645 :
    indexedCliqueCoverage localPlan645 localIndex645 18039010513671 35113771234111 localTags645 = true := by decide +kernel

theorem localCovered645 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18039010513671 x) (upper : packedSubset x 35113771234111)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan645 localIndex645 localIndexSound645
    localCoverage645 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows645 kept (equal rfl ▸ correct) noClique

private def localKeys646 : List Nat := []

private def localRows646 : List LiftReceipt := []

private theorem alignedRows646 :
    localRows646.map (fun row => row.record.core) = localKeys646 := by rfl

private def localPlan646 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch4[23]'(by decide), batch65[60]'(by decide), batch65[61]'(by decide)
]
  ears := #[]
  accepted := localKeys646.contains
  exactCore := true

private def localIndex646 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901563171471, 3, [6, 8, 9], 37⟩, ⟨18039006319255, 3, [0, 3, 8, 9], 36⟩, ⟨18039006319271, 3, [0, 3, 8, 9], 43⟩
]

private theorem localIndexSound646 : checkSeedIndex localPlan646 localIndex646 = true :=
  index_of_summary_map localPlan646 (by decide +kernel)

private def localTags646 : Array Nat :=
  #[
  4405931987586821145204034512157489512317807851968069640, 17592454549506
]

private theorem localCoverage646 :
    indexedCliqueCoverage localPlan646 localIndex646 18039010513543 35113771234239 localTags646 = true := by decide +kernel

theorem localCovered646 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18039010513543 x) (upper : packedSubset x 35113771234239)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan646 localIndex646 localIndexSound646
    localCoverage646 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows646 kept (equal rfl ▸ correct) noClique

private def localKeys647 : List Nat := []

private def localRows647 : List LiftReceipt := []

private theorem alignedRows647 :
    localRows647.map (fun row => row.record.core) = localKeys647 := by rfl

private def localPlan647 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch4[22]'(by decide), batch4[23]'(by decide), batch22[36]'(by decide), batch23[58]'(by decide), batch23[60]'(by decide)
]
  ears := #[]
  accepted := localKeys647.contains
  exactCore := true

private def localIndex647 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901563171415, 3, [0, 3, 8, 9], 36⟩, ⟨17901563171471, 3, [6, 8, 9], 37⟩, ⟨18038997926735, 3, [1, 2, 8, 9], 35⟩, ⟨18039006315087, 2, [1, 2, 6, 8, 9], 31⟩, ⟨18039006315111, 3, [0, 3, 8, 9], 39⟩
]

private theorem localIndexSound647 : checkSeedIndex localPlan647 localIndex647 = true :=
  index_of_summary_map localPlan647 (by decide +kernel)

private def localTags647 : Array Nat :=
  #[
  478910702595436666134229824990719142528908219887648775, 392420625835111244138727592977425566580098422589729538094, 71
]

private theorem localCoverage647 :
    indexedCliqueCoverage localPlan647 localIndex647 18039010513479 35113771234303 localTags647 = true := by decide +kernel

theorem localCovered647 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18039010513479 x) (upper : packedSubset x 35113771234303)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan647 localIndex647 localIndexSound647
    localCoverage647 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows647 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8

namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys648 : List Nat := []

private def localRows648 : List LiftReceipt := []

private theorem alignedRows648 :
    localRows648.map (fun row => row.record.core) = localKeys648 := by rfl

private def localPlan648 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  
]
  ears := #[]
  accepted := localKeys648.contains
  exactCore := true

private def localIndex648 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound648 : checkSeedIndex localPlan648 localIndex648 = true :=
  index_of_summary_map localPlan648 (by decide +kernel)

private def localTags648 : Array Nat :=
  #[
  45
]

private theorem localCoverage648 :
    indexedCliqueCoverage localPlan648 localIndex648 18039010511367 35113771232255 localTags648 = true := by decide +kernel

theorem localCovered648 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18039010511367 x) (upper : packedSubset x 35113771232255)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan648 localIndex648 localIndexSound648
    localCoverage648 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows648 kept (equal rfl ▸ correct) noClique

private def localKeys649 : List Nat := [18039010515495, 18039010777639, 18039044069927, 18039044332071, 18041157999143, 18041158261287, 18041191553575, 18041191815719, 18047600450087, 18047600712231, 18047634004519, 18047634266663, 18049747933735, 18049748195879, 18049781488167, 18049781750311, 19138522143271, 19138522405415, 19138555697703, 19138555959847, 19140669626919, 19140669889063, 19140703181351, 19140703443495, 19147112077863, 19147112340007, 19147145632295, 19147145894439, 19149259561511, 19149259823655, 19149293115943, 19149293378087, 22437057026599, 22437057288743, 22437090581031, 22437090843175, 22439204510247, 22439204772391, 22439238064679, 22439238326823, 22445646961191, 22445647223335, 22445680515623, 22445680777767, 22447794444839, 22447794706983, 22447827999271, 22447828261415, 23536568654375, 23536568916519, 23536602208807, 23536602470951, 23538716138023, 23538716400167, 23538749692455, 23538749954599, 23545158588967, 23545158851111, 23545192143399, 23545192405543, 23547306072615, 23547306334759, 23547339627047, 23547339889191]

private def localRows649 : List LiftReceipt := [liftRows229[7]'(by decide), liftRows230[7]'(by decide), liftRows229[23]'(by decide), liftRows230[23]'(by decide), liftRows229[15]'(by decide), liftRows230[15]'(by decide), liftRows229[31]'(by decide), liftRows230[31]'(by decide), liftRows229[11]'(by decide), liftRows230[11]'(by decide), liftRows229[27]'(by decide), liftRows230[27]'(by decide), liftRows229[19]'(by decide), liftRows230[19]'(by decide), liftRows230[3]'(by decide), liftRows231[3]'(by decide), liftRows229[9]'(by decide), liftRows230[9]'(by decide), liftRows229[25]'(by decide), liftRows230[25]'(by decide), liftRows229[17]'(by decide), liftRows230[17]'(by decide), liftRows230[1]'(by decide), liftRows231[1]'(by decide), liftRows229[13]'(by decide), liftRows230[13]'(by decide), liftRows229[29]'(by decide), liftRows230[29]'(by decide), liftRows229[21]'(by decide), liftRows230[21]'(by decide), liftRows230[5]'(by decide), liftRows231[5]'(by decide), liftRows229[8]'(by decide), liftRows230[8]'(by decide), liftRows229[24]'(by decide), liftRows230[24]'(by decide), liftRows229[16]'(by decide), liftRows230[16]'(by decide), liftRows230[0]'(by decide), liftRows231[0]'(by decide), liftRows229[12]'(by decide), liftRows230[12]'(by decide), liftRows229[28]'(by decide), liftRows230[28]'(by decide), liftRows229[20]'(by decide), liftRows230[20]'(by decide), liftRows230[4]'(by decide), liftRows231[4]'(by decide), liftRows229[10]'(by decide), liftRows230[10]'(by decide), liftRows229[26]'(by decide), liftRows230[26]'(by decide), liftRows229[18]'(by decide), liftRows230[18]'(by decide), liftRows230[2]'(by decide), liftRows231[2]'(by decide), liftRows229[14]'(by decide), liftRows230[14]'(by decide), liftRows229[30]'(by decide), liftRows230[30]'(by decide), liftRows229[22]'(by decide), liftRows230[22]'(by decide), liftRows230[6]'(by decide), liftRows231[6]'(by decide)]

private theorem alignedRows649 :
    localRows649.map (fun row => row.record.core) = localKeys649 := by rfl

private def localPlan649 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch7[22]'(by decide), batch24[8]'(by decide), batch25[5]'(by decide), batch26[32]'(by decide), batch27[20]'(by decide), batch30[20]'(by decide),
  batch36[1]'(by decide), batch40[29]'(by decide), batch65[31]'(by decide), batch67[14]'(by decide), batch70[6]'(by decide), batch72[2]'(by decide),
  batch73[45]'(by decide), batch79[28]'(by decide), batch79[30]'(by decide), batch87[10]'(by decide), batch88[5]'(by decide), batch94[48]'(by decide),
  batch98[2]'(by decide), batch98[3]'(by decide)
]
  ears := #[]
  accepted := localKeys649.contains
  exactCore := true

private def localIndex649 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901576014343, 2, [0, 1, 3, 4, 6], 25⟩, ⟨18039006323239, 3, [0, 3, 4, 8], 31⟩, ⟨17764187390503, 2, [0, 2, 4, 5, 6], 23⟩, ⟨18043293155879, 3, [0, 7, 8, 9], 35⟩, ⟨17781333443111, 3, [5, 7, 8, 9], 25⟩, ⟨18588762128935, 3, [1, 3, 8], 21⟩,
  ⟨20238021444135, 3, [1, 4, 8], 21⟩, ⟨26568802976295, 2, [0, 1, 6, 8, 9], 14⟩, ⟨18038998452775, 3, [0, 3, 5, 9], 49⟩, ⟨18039065037351, 3, [0, 3, 4, 6], 30⟩, ⟨18043292895783, 3, [0, 7, 8, 9], 35⟩, ⟨18056181989927, 2, [0, 3, 7, 8, 9], 20⟩,
  ⟨18588753742375, 2, [0, 2, 3, 4, 6], 19⟩, ⟨20238029572647, 3, [0, 3, 4, 8], 21⟩, ⟨19963155857959, 3, [0, 6, 8, 9], 29⟩, ⟨26560246600231, 3, [0, 3, 6, 8], 20⟩, ⟨27659724673575, 3, [0, 3, 8], 26⟩, ⟨18039014707751, 3, [0, 4, 6, 8], 41⟩,
  ⟨26697652259367, 3, [0, 8, 9], 26⟩, ⟨26835099341351, 3, [0, 3, 8], 19⟩
]

private theorem localIndexSound649 : checkSeedIndex localPlan649 localIndex649 = true :=
  index_of_summary_map localPlan649 (by decide +kernel)

private def localTags649 : Array Nat :=
  #[
  3256601254607680139049144342970379946981235082671292421, 3933025225464215365082517498440126053025055758982053927, 3735507663506829392635175392869734922202545414837305386, 4022860807975247019768155760555908099724754484432797736,
  3160818912656547705435437223168329434331539851893997611, 393570025168906848780500426257777950853480997622471131170, 3262555503177391359456756373948383502062511210841636905, 3933025225196606422700149070003747262581224298382884903,
  393186888220718049341614799102455193356639874699080957994, 393755641722765219432494059676494782116305910660767612954, 393755641722766604041476214993941938003881108211963461675, 4124578308343194658202243958802682121580916220539703309,
  393665788602191318863250496940454434650518584466954715183, 4501768496800599000376152045404177440928889922658766860, 4501768587542333254907036262212425569075587591541821455, 392989393952332275003314886162919627525641317336512073744,
  392989393952333656890038106112859075705075160637342941227, 2969248110027757063384221139634398631325315075475771406, 4501768587609235490502628131636957662945730590893211680, 393474225288733975997128832929306417952521210922615050258,
  392989393952333656890038106112859075703929540027382632459, 393378453086396460623802562355287527904174251753362493446, 4124594384861205298134344199335842000694114967898558467, 393665801755706054841423491445344742545722535807246532655,
  4501768587363927293318791277080064761946598614594424844, 393474236980546367937565402237457795589952494574626541575, 4022860717232131899340382847367440085295868219335315467, 393755641722765219432494381506213661235326490862861353003,
  4118643150060188369397556852767988402326748800165543979, 4124578308343194658202243963723085174984014267226193967, 3927078284404074068174510355481939037321437442214395951, 4501768496800599021509123114418887737494253587013500970,
  4022860717232131899340705073232042484525255695606157328, 392989393952332275003315208626454135351074904982363766827, 5987863731796821878823321047576097649032988453699627
]

private theorem localCoverage649 :
    indexedCliqueCoverage localPlan649 localIndex649 18039010515463 35113771235879 localTags649 = true := by decide +kernel

theorem localCovered649 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18039010515463 x) (upper : packedSubset x 35113771235879)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan649 localIndex649 localIndexSound649
    localCoverage649 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows649 kept (equal rfl ▸ correct) noClique

private def localKeys650 : List Nat := [18039010515511, 18039010777655, 18039044069943, 18039044332087, 18041157999159, 18041158261303, 18041191553591, 18041191815735, 18047600450103, 18047600712247, 18047634004535, 18047634266679, 18049747933751, 18049748195895, 18049781488183, 18049781750327, 19138522143287, 19138522405431, 19138555697719, 19138555959863, 19140669626935, 19140669889079, 19140703181367, 19140703443511, 19147112077879, 19147112340023, 19147145632311, 19147145894455, 19149259561527, 19149259823671, 19149293115959, 19149293378103, 22437057026615, 22437057288759, 22437090581047, 22437090843191, 22439204510263, 22439204772407, 22439238064695, 22439238326839, 22445646961207, 22445647223351, 22445680515639, 22445680777783, 22447794444855, 22447794706999, 22447827999287, 22447828261431, 23536568654391, 23536568916535, 23536602208823, 23536602470967, 23538716138039, 23538716400183, 23538749692471, 23538749954615, 23545158588983, 23545158851127, 23545192143415, 23545192405559, 23547306072631, 23547306334775, 23547339627063, 23547339889207]

private def localRows650 : List LiftReceipt := [liftRows231[7]'(by decide), liftRows232[7]'(by decide), liftRows231[23]'(by decide), liftRows232[23]'(by decide), liftRows231[15]'(by decide), liftRows232[15]'(by decide), liftRows231[31]'(by decide), liftRows232[31]'(by decide), liftRows231[11]'(by decide), liftRows232[11]'(by decide), liftRows231[27]'(by decide), liftRows232[27]'(by decide), liftRows231[19]'(by decide), liftRows232[19]'(by decide), liftRows232[3]'(by decide), liftRows233[3]'(by decide), liftRows231[9]'(by decide), liftRows232[9]'(by decide), liftRows231[25]'(by decide), liftRows232[25]'(by decide), liftRows231[17]'(by decide), liftRows232[17]'(by decide), liftRows232[1]'(by decide), liftRows233[1]'(by decide), liftRows231[13]'(by decide), liftRows232[13]'(by decide), liftRows231[29]'(by decide), liftRows232[29]'(by decide), liftRows231[21]'(by decide), liftRows232[21]'(by decide), liftRows232[5]'(by decide), liftRows233[5]'(by decide), liftRows231[8]'(by decide), liftRows232[8]'(by decide), liftRows231[24]'(by decide), liftRows232[24]'(by decide), liftRows231[16]'(by decide), liftRows232[16]'(by decide), liftRows232[0]'(by decide), liftRows233[0]'(by decide), liftRows231[12]'(by decide), liftRows232[12]'(by decide), liftRows231[28]'(by decide), liftRows232[28]'(by decide), liftRows231[20]'(by decide), liftRows232[20]'(by decide), liftRows232[4]'(by decide), liftRows233[4]'(by decide), liftRows231[10]'(by decide), liftRows232[10]'(by decide), liftRows231[26]'(by decide), liftRows232[26]'(by decide), liftRows231[18]'(by decide), liftRows232[18]'(by decide), liftRows232[2]'(by decide), liftRows233[2]'(by decide), liftRows231[14]'(by decide), liftRows232[14]'(by decide), liftRows231[30]'(by decide), liftRows232[30]'(by decide), liftRows231[22]'(by decide), liftRows232[22]'(by decide), liftRows232[6]'(by decide), liftRows233[6]'(by decide)]

private theorem alignedRows650 :
    localRows650.map (fun row => row.record.core) = localKeys650 := by rfl

private def localPlan650 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[34]'(by decide), batch1[0]'(by decide), batch1[33]'(by decide), batch1[52]'(by decide), batch3[22]'(by decide), batch6[59]'(by decide),
  batch7[22]'(by decide), batch9[32]'(by decide), batch17[44]'(by decide), batch21[25]'(by decide), batch21[45]'(by decide), batch22[17]'(by decide),
  batch27[31]'(by decide), batch33[52]'(by decide), batch33[57]'(by decide), batch34[13]'(by decide), batch38[61]'(by decide)
]
  ears := #[]
  accepted := localKeys650.contains
  exactCore := true

private def localIndex650 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901626343959, 2, [0, 1, 4, 5, 6], 22⟩, ⟨17918772396567, 3, [5, 7, 8, 9], 25⟩, ⟨26706241929751, 2, [0, 2, 6, 8, 9], 13⟩, ⟨17901558983223, 3, [0, 1, 4, 9], 35⟩, ⟨17901559499319, 2, [0, 3, 4, 5, 9], 26⟩, ⟨17901575756311, 3, [0, 3, 4, 6], 29⟩,
  ⟨17901576014343, 2, [0, 1, 3, 4, 6], 25⟩, ⟨17901630276151, 3, [0, 6, 8, 9], 30⟩, ⟨17905853946391, 3, [0, 3, 7, 9], 41⟩, ⟨17918738844215, 3, [0, 3, 6, 7], 25⟩, ⟨17918739108375, 3, [0, 4, 7, 9], 31⟩, ⟨17920886327831, 3, [0, 4, 7, 9], 31⟩,
  ⟨18451314788919, 2, [0, 1, 4, 8, 9], 18⟩, ⟨20100582494743, 2, [0, 1, 4, 8, 9], 16⟩, ⟨20100586422839, 3, [6, 8, 9], 20⟩, ⟨20100594811415, 3, [0, 6, 8, 9], 29⟩, ⟨26697651999287, 3, [0, 8, 9], 24⟩
]

private theorem localIndexSound650 : checkSeedIndex localPlan650 localIndex650 = true :=
  index_of_summary_map localPlan650 (by decide +kernel)

private def localTags650 : Array Nat :=
  #[
  3256601254607680139049144342970379946981235082671226885, 3933026686898950460389843595015864071697117549764804647, 3735507663462230284225067186872977384536561706861264938, 4022860808019846808753382402140617590298940902730170408,
  3160818912611945534473642293458611470467630285085147179, 393761582727010172895070888134541636869698689555958792226, 3262552580174117378215653808455644996245686762512973865, 3933028148088377358513331965524921532462333834998317095,
  392995323355061937082122299971126390095881631427656876074, 393851422694069337486141456365691676440282081855904088090, 393851422694070722435405978604077295791232449793116536875, 4124571000835008003687652940378518540165817927992086543,
  393761562265987250262357341126934491254937004909371981871, 4501768496800599000376152045404177440928889914068635660, 4501768587564634000105566885353961324242005575443615760, 392510489095811684735077902716935155905759616935899631632,
  392510489095813064920389288062182286768321548956321382443, 2969248110027757063384220822707241427538538083895742479, 4501768587564634000105566885353886226400433867881250848, 393474235519245437313449260355100246966502348514143309840,
  392510489095813064920389288062182286767175646892859199497, 393186891143765922069897403749053841591978150696868974605, 4124591461857930636328507791966176568128075656033472520, 393570020784401936787776094756147848221746364642174697519,
  4501768587252423567326138161372386170583356807064391692, 393474235518933226880669830521924471710984545143444279298, 4022860717232131899340382847367440085295868210745708554, 393851422694069337486141778750008902084972639846275153963,
  4118643150060188369397556852764361624867623437664714795, 4124571000835008003687652945297712575515580989840687151, 3927078284404074068174510355487983777099975026049941551, 4501768496800599021503930659104027881337329378573090858,
  4022860717232131899340705548601017551664537183160307728, 392510489095811684735078225101235456587831638245789073451, 5990786645870544574354563904413427616854294339190827
]

private theorem localCoverage650 :
    indexedCliqueCoverage localPlan650 localIndex650 18039010515479 35113771235895 localTags650 = true := by decide +kernel

theorem localCovered650 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18039010515479 x) (upper : packedSubset x 35113771235895)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan650 localIndex650 localIndexSound650
    localCoverage650 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows650 kept (equal rfl ▸ correct) noClique

private def localKeys651 : List Nat := []

private def localRows651 : List LiftReceipt := []

private theorem alignedRows651 :
    localRows651.map (fun row => row.record.core) = localKeys651 := by rfl

private def localPlan651 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch4[27]'(by decide)
]
  ears := #[]
  accepted := localKeys651.contains
  exactCore := true

private def localIndex651 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901563173391, 3, [4, 6, 8, 9], 44⟩
]

private theorem localIndexSound651 : checkSeedIndex localPlan651 localIndex651 = true :=
  index_of_summary_map localPlan651 (by decide +kernel)

private def localTags651 : Array Nat :=
  #[
  4096
]

private theorem localCoverage651 :
    indexedCliqueCoverage localPlan651 localIndex651 18039010515471 35113771235903 localTags651 = true := by decide +kernel

theorem localCovered651 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18039010515471 x) (upper : packedSubset x 35113771235903)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan651 localIndex651 localIndexSound651
    localCoverage651 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows651 kept (equal rfl ▸ correct) noClique

private def localKeys652 : List Nat := []

private def localRows652 : List LiftReceipt := []

private theorem alignedRows652 :
    localRows652.map (fun row => row.record.core) = localKeys652 := by rfl

private def localPlan652 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch4[16]'(by decide), batch65[58]'(by decide), batch95[25]'(by decide)
]
  ears := #[]
  accepted := localKeys652.contains
  exactCore := true

private def localIndex652 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901563169551, 2, [1, 6, 8, 9], 31⟩, ⟨18039006317335, 3, [0, 3, 8, 9], 45⟩, ⟨18039002123047, 3, [0, 3, 8, 9], 36⟩
]

private theorem localIndexSound652 : checkSeedIndex localPlan652 localIndex652 = true :=
  index_of_summary_map localPlan652 (by decide +kernel)

private def localTags652 : Array Nat :=
  #[
  324523506703104458080816938090499
]

private theorem localCoverage652 :
    indexedCliqueCoverage localPlan652 localIndex652 18039010515719 35113771236159 localTags652 = true := by decide +kernel

theorem localCovered652 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18039010515719 x) (upper : packedSubset x 35113771236159)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan652 localIndex652 localIndexSound652
    localCoverage652 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows652 kept (equal rfl ▸ correct) noClique

private def localKeys653 : List Nat := []

private def localRows653 : List LiftReceipt := []

private theorem alignedRows653 :
    localRows653.map (fun row => row.record.core) = localKeys653 := by rfl

private def localPlan653 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  
]
  ears := #[]
  accepted := localKeys653.contains
  exactCore := true

private def localIndex653 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound653 : checkSeedIndex localPlan653 localIndex653 = true :=
  index_of_summary_map localPlan653 (by decide +kernel)

private def localTags653 : Array Nat :=
  #[
  438089613320
]

private theorem localCoverage653 :
    indexedCliqueCoverage localPlan653 localIndex653 18039010515591 35113771236287 localTags653 = true := by decide +kernel

theorem localCovered653 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18039010515591 x) (upper : packedSubset x 35113771236287)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan653 localIndex653 localIndexSound653
    localCoverage653 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows653 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8

namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys654 : List Nat := []

private def localRows654 : List LiftReceipt := []

private theorem alignedRows654 :
    localRows654.map (fun row => row.record.core) = localKeys654 := by rfl

private def localPlan654 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch4[13]'(by decide), batch4[22]'(by decide), batch23[60]'(by decide)
]
  ears := #[]
  accepted := localKeys654.contains
  exactCore := true

private def localIndex654 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩, ⟨17901563171415, 3, [0, 3, 8, 9], 36⟩, ⟨18039006315111, 3, [0, 3, 8, 9], 39⟩
]

private theorem localIndexSound654 : checkSeedIndex localPlan654 localIndex654 = true :=
  index_of_summary_map localPlan654 (by decide +kernel)

private def localTags654 : Array Nat :=
  #[
  478910702595435645292321200577538551504941233824333831, 8081326978265571984545377550382
]

private theorem localCoverage654 :
    indexedCliqueCoverage localPlan654 localIndex654 18039010515527 35113771236351 localTags654 = true := by decide +kernel

theorem localCovered654 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18039010515527 x) (upper : packedSubset x 35113771236351)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan654 localIndex654 localIndexSound654
    localCoverage654 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows654 kept (equal rfl ▸ correct) noClique

private def localKeys655 : List Nat := []

private def localRows655 : List LiftReceipt := []

private theorem alignedRows655 :
    localRows655.map (fun row => row.record.core) = localKeys655 := by rfl

private def localPlan655 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch4[11]'(by decide), batch4[22]'(by decide), batch4[23]'(by decide), batch4[25]'(by decide), batch4[26]'(by decide), batch6[37]'(by decide),
  batch6[40]'(by decide), batch22[36]'(by decide), batch22[40]'(by decide), batch22[43]'(by decide), batch23[58]'(by decide), batch23[63]'(by decide),
  batch24[3]'(by decide), batch66[37]'(by decide)
]
  ears := #[]
  accepted := localKeys655.contains
  exactCore := true

private def localIndex655 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901563168535, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17901563171415, 3, [0, 3, 8, 9], 36⟩, ⟨17901563171471, 3, [6, 8, 9], 37⟩, ⟨17901563172367, 3, [4, 6, 8, 9], 36⟩, ⟨17901563172375, 3, [3, 4, 6, 8], 35⟩, ⟨17901571555983, 3, [1, 6, 8, 9], 35⟩,
  ⟨17901571556887, 3, [4, 6, 8, 9], 36⟩, ⟨18038997926735, 3, [1, 2, 8, 9], 35⟩, ⟨18038997927527, 2, [0, 1, 3, 8], 29⟩, ⟨18038997927719, 2, [0, 3, 4, 8, 9], 29⟩, ⟨18039006315087, 2, [1, 2, 6, 8, 9], 31⟩, ⟨18039006315279, 3, [5, 6, 8], 35⟩,
  ⟨18039006316071, 2, [0, 3, 4, 6, 8], 29⟩, ⟨18039006316047, 3, [2, 3, 4, 8], 46⟩
]

private theorem localIndexSound655 : checkSeedIndex localPlan655 localIndex655 = true :=
  index_of_summary_map localPlan655 (by decide +kernel)

private def localTags655 : Array Nat :=
  #[
  389119056544280506938698301778380588357494027372462091, 287408681665837574110671677031270731862160952512614413, 4405931987586821123977600911286132313670771259470053380, 4310155492199762428811441508934757310794726549420904456,
  293333700558226726181619118862589877626728497805656135, 393468297346503786692177534919162087378611683443888947204, 287354606082952522962865229104753340746318435588378628, 4405931987586821123977608358730990821325738392984813572,
  6892904540624269404409392336904
]

private theorem localCoverage655 :
    indexedCliqueCoverage localPlan655 localIndex655 18039010510343 35113771237375 localTags655 = true := by decide +kernel

theorem localCovered655 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18039010510343 x) (upper : packedSubset x 35113771237375)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan655 localIndex655 localIndexSound655
    localCoverage655 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows655 kept (equal rfl ▸ correct) noClique

private def localKeys656 : List Nat := [18039010640423, 22437057151527]

private def localRows656 : List LiftReceipt := [liftRows233[7]'(by decide), liftRows233[8]'(by decide)]

private theorem alignedRows656 :
    localRows656.map (fun row => row.record.core) = localKeys656 := by rfl

private def localPlan656 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch0[61]'(by decide), batch4[13]'(by decide), batch4[15]'(by decide), batch4[16]'(by decide), batch4[22]'(by decide), batch4[23]'(by decide),
  batch4[27]'(by decide), batch5[4]'(by decide), batch5[6]'(by decide), batch5[7]'(by decide), batch6[23]'(by decide), batch7[46]'(by decide),
  batch9[16]'(by decide), batch16[28]'(by decide), batch18[10]'(by decide), batch20[11]'(by decide), batch23[11]'(by decide), batch23[12]'(by decide),
  batch23[21]'(by decide), batch23[60]'(by decide), batch24[7]'(by decide), batch24[8]'(by decide), batch24[13]'(by decide), batch24[14]'(by decide),
  batch24[33]'(by decide), batch24[50]'(by decide), batch25[3]'(by decide), batch25[4]'(by decide), batch26[16]'(by decide), batch27[16]'(by decide),
  batch28[23]'(by decide), batch30[20]'(by decide), batch30[61]'(by decide), batch33[62]'(by decide), batch41[1]'(by decide), batch43[13]'(by decide),
  batch43[45]'(by decide), batch45[51]'(by decide), batch45[60]'(by decide), batch64[42]'(by decide), batch64[57]'(by decide), batch64[58]'(by decide),
  batch64[59]'(by decide), batch64[62]'(by decide), batch64[63]'(by decide), batch65[23]'(by decide), batch65[31]'(by decide), batch66[16]'(by decide),
  batch66[17]'(by decide), batch66[18]'(by decide), batch66[26]'(by decide), batch66[28]'(by decide), batch66[34]'(by decide), batch66[58]'(by decide),
  batch66[59]'(by decide), batch67[7]'(by decide), batch67[14]'(by decide), batch70[6]'(by decide), batch70[23]'(by decide), batch79[30]'(by decide),
  batch94[31]'(by decide), batch94[32]'(by decide), batch94[33]'(by decide), batch94[41]'(by decide), batch94[42]'(by decide), batch94[43]'(by decide),
  batch94[44]'(by decide), batch94[45]'(by decide), batch94[46]'(by decide), batch94[47]'(by decide), batch96[11]'(by decide), batch96[51]'(by decide)
]
  ears := #[]
  accepted := localKeys656.contains
  exactCore := true

private def localIndex656 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17918743036439, 3, [0, 3, 7, 9], 21⟩, ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩, ⟨17901563169423, 3, [6, 8, 9], 43⟩, ⟨17901563169551, 2, [1, 6, 8, 9], 31⟩, ⟨17901563171415, 3, [0, 3, 8, 9], 36⟩, ⟨17901563171471, 3, [6, 8, 9], 37⟩,
  ⟨17901563173391, 3, [4, 6, 8, 9], 44⟩, ⟨17901563298383, 3, [1, 8, 9], 35⟩, ⟨17901563298447, 3, [5, 8, 9], 33⟩, ⟨17901563298575, 3, [1, 5, 8, 9], 39⟩, ⟨17901567494671, 3, [1, 4, 8, 9], 33⟩, ⟨17901580075543, 2, [0, 3, 4, 8, 9], 25⟩,
  ⟨17901626212919, 3, [0, 8, 9], 26⟩, ⟨17903710781975, 3, [0, 5, 6, 9], 40⟩, ⟨17905858265623, 3, [0, 3, 5, 9], 39⟩, ⟨17910153232919, 3, [0, 6, 7, 9], 32⟩, ⟨18038998057559, 2, [0, 2, 3, 5, 9], 30⟩, ⟨18038998057575, 3, [0, 3, 5], 31⟩,
  ⟨18038998061583, 2, [2, 4, 8, 9], 31⟩, ⟨18039006315111, 3, [0, 3, 8, 9], 39⟩, ⟨18039006323223, 3, [0, 3, 4, 8], 39⟩, ⟨18039006323239, 3, [0, 3, 4, 8], 31⟩, ⟨18039006446095, 3, [2, 5, 9], 33⟩, ⟨18039006446103, 3, [0, 3, 7, 8], 17⟩,
  ⟨18039014834727, 3, [0, 4, 5, 8], 30⟩, ⟨18039031611927, 3, [0, 5, 8, 9], 31⟩, ⟨18039065166359, 2, [0, 3, 6, 7, 8], 23⟩, ⟨18039065166375, 3, [0, 3, 6], 26⟩, ⟨18041145541159, 3, [0, 7, 8, 9], 27⟩, ⟨17781308277287, 3, [0, 3, 7, 9], 21⟩,
  ⟨18451323306519, 3, [0, 4, 5], 22⟩, ⟨18588762128935, 3, [1, 3, 8], 21⟩, ⟨19001074926103, 3, [0, 3, 5], 23⟩, ⟨20100586553879, 3, [4, 7, 8], 18⟩, ⟨31233137459751, 3, [0, 1, 7, 8], 17⟩, ⟨17901563298711, 3, [0, 3, 5, 9], 41⟩,
  ⟨17901563822647, 3, [0, 3, 8, 9], 29⟩, ⟨17901571687063, 3, [0, 3, 8, 9], 41⟩, ⟨17901572211223, 3, [0, 5, 6, 9], 35⟩, ⟨18038997936679, 3, [0, 3, 4, 6], 33⟩, ⟨18038998059687, 3, [0, 3, 4, 9], 43⟩, ⟨18038998059799, 3, [0, 3, 5, 9], 49⟩,
  ⟨18038998059815, 3, [0, 3, 4, 9], 33⟩, ⟨18038998061735, 3, [0, 1, 3, 9], 43⟩, ⟨18038998061847, 3, [0, 3, 4, 9], 43⟩, ⟨18038998321703, 3, [0, 4, 5, 7], 31⟩, ⟨18038998452775, 3, [0, 3, 5, 9], 49⟩, ⟨18039006446247, 3, [0, 3, 8, 9], 39⟩,
  ⟨18039006446359, 3, [0, 3, 8, 9], 45⟩, ⟨18039006448151, 3, [0, 3, 8, 9], 29⟩, ⟨18039006708247, 3, [0, 5, 8, 9], 35⟩, ⟨17764128936487, 3, [0, 3, 4, 5], 31⟩, ⟨18039007101479, 3, [0, 3, 5, 8], 43⟩, ⟨17764153707047, 3, [0, 3, 6, 9], 32⟩,
  ⟨17764153709095, 3, [0, 3, 5, 6], 28⟩, ⟨17764162093607, 3, [0, 3, 5, 6], 28⟩, ⟨18039065037351, 3, [0, 3, 4, 6], 30⟩, ⟨18043292895783, 3, [0, 7, 8, 9], 35⟩, ⟨18043297088039, 3, [0, 3, 8, 9], 39⟩, ⟨19963155857959, 3, [0, 6, 8, 9], 29⟩,
  ⟨17764128541239, 3, [0, 3, 8, 9], 35⟩, ⟨18039006450471, 3, [0, 3, 4, 5], 33⟩, ⟨18039006452247, 3, [0, 3, 8, 9], 35⟩, ⟨18039002251831, 3, [0, 3, 8, 9], 23⟩, ⟨18039002252071, 3, [0, 3, 8, 9], 36⟩, ⟨18039002253863, 3, [0, 3, 8, 9], 24⟩,
  ⟨18039002255895, 3, [0, 3, 8, 9], 35⟩, ⟨18039002255911, 3, [0, 3, 8, 9], 24⟩, ⟨18039002513959, 3, [0, 5, 8, 9], 27⟩, ⟨18039002776103, 3, [0, 5, 6, 9], 29⟩, ⟨17772718473767, 3, [0, 3, 6, 7], 28⟩, ⟨18863635972647, 3, [0, 3, 8, 9], 36⟩
]

private theorem localIndexSound656 : checkSeedIndex localPlan656 localIndex656 = true :=
  index_of_summary_map localPlan656 (by decide +kernel)

private def localTags656 : Array Nat :=
  #[
  1819864762097640316148803026286215821652746758924271627, 4118643150060188369397556847851211903877053527262560280, 395006796828890633995857228517536477789507538362712850479, 1245160026275300846931904467694001797048888978706993179,
  3927078284404074068174510350563953649944489787382759442, 395964537850351325425019595172621702079089347941600661527, 393665870445948494111278557913131431857594126836883001394, 4405931987586821145318266548438447305060308463276265485,
  293341008802349882130562933803653380150500420100296768, 4405931987586821123977600911290968662595968405118189572, 287354697426809620195766563124494221703090708717506577, 383128269899792550894314210854651405145059106593505284,
  394910972012469100642222581941405965183689045796956536837, 398646419662462822930985835311367029749392700300347314230, 478910702594044571017890111559899296992712103435636754, 676460509469307252484866149499807238314476982699229230,
  4405931987586821145240380827872272587443982802874466312, 6806442672241531417986998838190313584194678693782884371, 2298771080231360412176133651123203738438082632658321420, 484921951110276933622916752450077963830840897138458649,
  396341726485627328301599760272147809693816751057357897741, 383128361111244439374662691926510483966800718815498281, 394138764145632613067709311738593423229482643290179108869, 383128269901184327094912144098738722905296157506867216,
  478910702594044549739530051120745536474029611109187589, 395006795367276100141965873775640445977162704292254908462, 4405931987586821145235193126271417644120786813211447352, 9775648398900210825828757495617950912471078754868334634,
  478910702595435985590266358970369240258879244827361287, 392420631681452304640317225139287933219319945178253557806, 102
]

private theorem localCoverage656 :
    indexedCliqueCoverage localPlan656 localIndex656 18039010640391 35113771367423 localTags656 = true := by decide +kernel

theorem localCovered656 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18039010640391 x) (upper : packedSubset x 35113771367423)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan656 localIndex656 localIndexSound656
    localCoverage656 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows656 kept (equal rfl ▸ correct) noClique

private def localKeys657 : List Nat := []

private def localRows657 : List LiftReceipt := []

private theorem alignedRows657 :
    localRows657.map (fun row => row.record.core) = localKeys657 := by rfl

private def localPlan657 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch4[11]'(by decide), batch4[13]'(by decide), batch4[15]'(by decide), batch4[16]'(by decide), batch4[17]'(by decide), batch4[22]'(by decide),
  batch4[23]'(by decide), batch4[25]'(by decide), batch4[26]'(by decide), batch5[4]'(by decide), batch5[7]'(by decide), batch5[9]'(by decide),
  batch6[37]'(by decide), batch22[40]'(by decide), batch22[43]'(by decide), batch23[19]'(by decide), batch24[3]'(by decide), batch24[13]'(by decide)
]
  ears := #[]
  accepted := localKeys657.contains
  exactCore := true

private def localIndex657 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901563168535, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩, ⟨17901563169423, 3, [6, 8, 9], 43⟩, ⟨17901563169551, 2, [1, 6, 8, 9], 31⟩, ⟨17901563170319, 3, [4, 6, 8, 9], 38⟩, ⟨17901563171415, 3, [0, 3, 8, 9], 36⟩,
  ⟨17901563171471, 3, [6, 8, 9], 37⟩, ⟨17901563172367, 3, [4, 6, 8, 9], 36⟩, ⟨17901563172375, 3, [3, 4, 6, 8], 35⟩, ⟨17901563298383, 3, [1, 8, 9], 35⟩, ⟨17901563298575, 3, [1, 5, 8, 9], 39⟩, ⟨17901563299351, 2, [3, 4, 6, 8, 9], 30⟩,
  ⟨17901571555983, 3, [1, 6, 8, 9], 35⟩, ⟨18038997927527, 2, [0, 1, 3, 8], 29⟩, ⟨18038997927719, 2, [0, 3, 4, 8, 9], 29⟩, ⟨18038998058535, 3, [3, 4, 7], 32⟩, ⟨18039006316071, 2, [0, 3, 4, 6, 8], 29⟩, ⟨18039006446095, 3, [2, 5, 9], 33⟩
]

private theorem localIndexSound657 : checkSeedIndex localPlan657 localIndex657 = true :=
  index_of_summary_map localPlan657 (by decide +kernel)

private def localTags657 : Array Nat :=
  #[
  393953137452740451834201877099665928542677978207329452043, 4405931987586821123977925667518233911204403975620395011, 766258092512659348581591455540650727982500744522305551, 393564078317807904745825256206150474288801058273649491971,
  574789685986915416975876323299183473362901616181186560, 478910702595438027305236755122639273963295446577709063, 392899542383912541996570289530587128549516623525828231214, 478910702594044549739854574540330625812873245922426883,
  392803768629441766668629734031772514314760811957004861486, 393378457380269749652319950574323543956036714969023451142, 478910702594044570986732844312720190068787438315311108, 676456124183859309638899021276118512058265304313102382,
  4405931987586821145209227601310947666605475204658561032, 1604894618032174796813
]

private theorem localCoverage657 :
    indexedCliqueCoverage localPlan657 localIndex657 18039010641415 35113771368447 localTags657 = true := by decide +kernel

theorem localCovered657 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18039010641415 x) (upper : packedSubset x 35113771368447)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan657 localIndex657 localIndexSound657
    localCoverage657 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows657 kept (equal rfl ▸ correct) noClique

private def localKeys658 : List Nat := []

private def localRows658 : List LiftReceipt := []

private theorem alignedRows658 :
    localRows658.map (fun row => row.record.core) = localKeys658 := by rfl

private def localPlan658 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  
]
  ears := #[]
  accepted := localKeys658.contains
  exactCore := true

private def localIndex658 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound658 : checkSeedIndex localPlan658 localIndex658 = true :=
  index_of_summary_map localPlan658 (by decide +kernel)

private def localTags658 : Array Nat :=
  #[
  1056564903953
]

private theorem localCoverage658 :
    indexedCliqueCoverage localPlan658 localIndex658 18039010574855 35113771433983 localTags658 = true := by decide +kernel

theorem localCovered658 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18039010574855 x) (upper : packedSubset x 35113771433983)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan658 localIndex658 localIndexSound658
    localCoverage658 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows658 kept (equal rfl ▸ correct) noClique

private def localKeys659 : List Nat := []

private def localRows659 : List LiftReceipt := []

private theorem alignedRows659 :
    localRows659.map (fun row => row.record.core) = localKeys659 := by rfl

private def localPlan659 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch1[6]'(by decide), batch4[11]'(by decide), batch4[13]'(by decide), batch4[16]'(by decide), batch4[22]'(by decide), batch4[23]'(by decide),
  batch4[25]'(by decide), batch4[26]'(by decide), batch4[27]'(by decide), batch4[39]'(by decide), batch4[40]'(by decide), batch4[41]'(by decide),
  batch4[43]'(by decide), batch4[44]'(by decide), batch4[45]'(by decide), batch4[46]'(by decide), batch4[47]'(by decide), batch4[49]'(by decide),
  batch4[51]'(by decide), batch4[53]'(by decide), batch5[23]'(by decide), batch5[38]'(by decide), batch5[39]'(by decide), batch7[44]'(by decide),
  batch22[40]'(by decide), batch22[43]'(by decide), batch22[62]'(by decide), batch23[1]'(by decide), batch23[3]'(by decide), batch23[7]'(by decide),
  batch23[46]'(by decide), batch23[58]'(by decide), batch24[30]'(by decide), batch24[48]'(by decide), batch25[1]'(by decide), batch26[13]'(by decide),
  batch26[29]'(by decide), batch43[32]'(by decide), batch46[54]'(by decide), batch64[44]'(by decide), batch66[1]'(by decide), batch66[3]'(by decide),
  batch66[38]'(by decide), batch94[36]'(by decide), batch94[39]'(by decide), batch94[40]'(by decide)
]
  ears := #[]
  accepted := localKeys659.contains
  exactCore := true

private def localIndex659 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨18039006315023, 3, [2, 3, 8], 26⟩, ⟨17901563168535, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩, ⟨17901563169551, 2, [1, 6, 8, 9], 31⟩, ⟨17901563171415, 3, [0, 3, 8, 9], 36⟩, ⟨17901563171471, 3, [6, 8, 9], 37⟩,
  ⟨17901563172367, 3, [4, 6, 8, 9], 36⟩, ⟨17901563172375, 3, [3, 4, 6, 8], 35⟩, ⟨17901563173391, 3, [4, 6, 8, 9], 44⟩, ⟨17901563200031, 2, [1, 5, 8, 9], 30⟩, ⟨17901563200047, 2, [1, 3, 8, 9], 29⟩, ⟨17901563200055, 3, [0, 5, 8, 9], 27⟩,
  ⟨17901563200087, 3, [3, 5, 8, 9], 45⟩, ⟨17901563200143, 3, [1, 5, 8], 35⟩, ⟨17901563200151, 3, [0, 3, 5, 9], 33⟩, ⟨17901563200271, 3, [1, 5, 8, 9], 46⟩, ⟨17901563200279, 3, [0, 3, 5, 9], 53⟩, ⟨17901563201047, 2, [3, 6, 7, 8], 30⟩,
  ⟨17901563204111, 3, [4, 6, 8, 9], 44⟩, ⟨17901563208207, 2, [1, 3, 4, 8], 28⟩, ⟨17901563462159, 3, [5, 8, 9], 40⟩, ⟨17901563724303, 2, [1, 3, 5, 8, 9], 26⟩, ⟨17901563724311, 3, [0, 3, 5, 9], 33⟩, ⟨17901579977239, 2, [0, 5, 6, 8], 25⟩,
  ⟨18038997927527, 2, [0, 1, 3, 8], 29⟩, ⟨18038997927719, 2, [0, 3, 4, 8, 9], 29⟩, ⟨18038997959271, 2, [0, 3, 5, 8, 9], 29⟩, ⟨18038997959463, 3, [0, 1, 3, 7], 35⟩, ⟨18038997960231, 2, [1, 4, 8, 9], 29⟩, ⟨18038997967399, 2, [0, 4, 5, 9], 28⟩,
  ⟨18038998483495, 2, [0, 1, 3, 5, 7], 26⟩, ⟨18039006315087, 2, [1, 2, 6, 8, 9], 31⟩, ⟨18039014736423, 2, [1, 4, 5, 9], 25⟩, ⟨18039031513639, 2, [0, 3, 5, 8, 9], 24⟩, ⟨17764187161127, 3, [9], 29⟩, ⟨18041145442855, 2, [0, 5, 7, 9], 22⟩,
  ⟨18043292926503, 2, [0, 1, 3, 5, 7], 21⟩, ⟨17901563462199, 3, [0, 5, 8, 9], 34⟩, ⟨17901584171535, 3, [1, 4, 5, 8], 27⟩, ⟨18038997959335, 2, [0, 1, 3, 5, 9], 30⟩, ⟨18039006349847, 3, [0, 3, 8, 9], 34⟩, ⟨18039006351895, 3, [0, 3, 8, 9], 34⟩,
  ⟨18039002153511, 3, [0, 5, 8, 9], 22⟩, ⟨18039006609959, 3, [0, 5, 7, 8], 31⟩, ⟨18039006348815, 3, [2, 4, 5, 8], 48⟩, ⟨18039002157607, 3, [0, 3, 8, 9], 34⟩
]

private theorem localIndexSound659 : checkSeedIndex localPlan659 localIndex659 = true :=
  index_of_summary_map localPlan659 (by decide +kernel)

private def localTags659 : Array Nat :=
  #[
  1724076484021246247956089747778181889658148044409602058, 395389884175763348152446918456430216557764912315580809235, 394432059847191479606340377501881906417848398127789969438, 394240494982183474587424138165890020283302219509267238949,
  4310155492378173835016210869394620195911711775720607763, 478910702594044549739855129154393426945514167400136707, 772256095276875690795002887335828327488924324483170350, 394048962269762712170892738593653875903324189925625495597,
  4405931987586821123977926063678389535447598968359616515, 766258092401161067174308934009340309783874267499073575, 394809230944761439443241413878755100887940692706320449539, 1149475513722418376157065378506115059677979770878889988,
  293341008869251437161420961351333608219213040034644013, 287354606081592733590329992198198140482258094279426052, 392708006657658933916720273995423025673222610986232774660, 478910702594044549739530051049343538591749175444508674,
  772256095031567153328799111840471963118844112321380398, 383128269899792572198627194027017252363634440765898797, 393761560895316549124664677292697710179642460669916086277, 392995352494574562739468300465438791971811285969000005640,
  478910702594044571002309814129785371234477441768689670, 676460508711075790652220385795250476301498790818086958, 383128269899824558704771921916117633150417704130379784, 29604799576431140515887079358950475169797
]

private theorem localCoverage659 :
    indexedCliqueCoverage localPlan659 localIndex659 18039010542087 35113771270143 localTags659 = true := by decide +kernel

theorem localCovered659 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18039010542087 x) (upper : packedSubset x 35113771270143)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan659 localIndex659 localIndexSound659
    localCoverage659 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows659 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8

namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def localKeys660 : List Nat := []

private def localRows660 : List LiftReceipt := []

private theorem alignedRows660 :
    localRows660.map (fun row => row.record.core) = localKeys660 := by rfl

private def localPlan660 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch4[11]'(by decide), batch4[13]'(by decide), batch4[15]'(by decide), batch4[16]'(by decide), batch4[17]'(by decide), batch4[22]'(by decide),
  batch4[23]'(by decide), batch4[27]'(by decide), batch4[43]'(by decide), batch4[44]'(by decide), batch4[45]'(by decide), batch4[46]'(by decide),
  batch4[47]'(by decide), batch4[49]'(by decide), batch4[51]'(by decide), batch5[4]'(by decide), batch5[39]'(by decide), batch6[41]'(by decide),
  batch7[44]'(by decide), batch8[42]'(by decide), batch9[14]'(by decide), batch16[25]'(by decide), batch18[9]'(by decide), batch22[40]'(by decide),
  batch22[43]'(by decide), batch22[62]'(by decide), batch23[1]'(by decide), batch23[3]'(by decide), batch23[7]'(by decide), batch23[46]'(by decide),
  batch23[58]'(by decide), batch24[7]'(by decide), batch24[13]'(by decide), batch24[30]'(by decide), batch24[48]'(by decide), batch25[1]'(by decide),
  batch26[13]'(by decide), batch26[29]'(by decide), batch26[49]'(by decide), batch41[27]'(by decide), batch45[51]'(by decide), batch64[44]'(by decide),
  batch65[4]'(by decide), batch65[8]'(by decide), batch65[9]'(by decide), batch65[11]'(by decide), batch66[21]'(by decide), batch66[26]'(by decide),
  batch66[38]'(by decide), batch94[36]'(by decide), batch94[40]'(by decide), batch98[49]'(by decide)
]
  ears := #[]
  accepted := localKeys660.contains
  exactCore := true

private def localIndex660 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨17901563168535, 2, [3, 4, 6, 8, 9], 30⟩, ⟨17901563169359, 3, [2, 4, 6, 9], 37⟩, ⟨17901563169423, 3, [6, 8, 9], 43⟩, ⟨17901563169551, 2, [1, 6, 8, 9], 31⟩, ⟨17901563170319, 3, [4, 6, 8, 9], 38⟩, ⟨17901563171415, 3, [0, 3, 8, 9], 36⟩,
  ⟨17901563171471, 3, [6, 8, 9], 37⟩, ⟨17901563173391, 3, [4, 6, 8, 9], 44⟩, ⟨17901563200087, 3, [3, 5, 8, 9], 45⟩, ⟨17901563200143, 3, [1, 5, 8], 35⟩, ⟨17901563200151, 3, [0, 3, 5, 9], 33⟩, ⟨17901563200271, 3, [1, 5, 8, 9], 46⟩,
  ⟨17901563200279, 3, [0, 3, 5, 9], 53⟩, ⟨17901563201047, 2, [3, 6, 7, 8], 30⟩, ⟨17901563204111, 3, [4, 6, 8, 9], 44⟩, ⟨17901563298383, 3, [1, 8, 9], 35⟩, ⟨17901563724311, 3, [0, 3, 5, 9], 33⟩, ⟨17901571557903, 3, [4, 6, 8, 9], 38⟩,
  ⟨17901579977239, 2, [0, 5, 6, 8], 25⟩, ⟨17901596754455, 3, [3, 5, 8, 9], 33⟩, ⟨17901626114583, 3, [9], 29⟩, ⟨17903710683671, 2, [0, 5, 7, 9], 22⟩, ⟨17905858167319, 2, [0, 2, 3, 5, 9], 21⟩, ⟨18038997927527, 2, [0, 1, 3, 8], 29⟩,
  ⟨18038997927719, 2, [0, 3, 4, 8, 9], 29⟩, ⟨18038997959271, 2, [0, 3, 5, 8, 9], 29⟩, ⟨18038997959463, 3, [0, 1, 3, 7], 35⟩, ⟨18038997960231, 2, [1, 4, 8, 9], 29⟩, ⟨18038997967399, 2, [0, 4, 5, 9], 28⟩, ⟨18038998483495, 2, [0, 1, 3, 5, 7], 26⟩,
  ⟨18039006315087, 2, [1, 2, 6, 8, 9], 31⟩, ⟨18039006323223, 3, [0, 3, 4, 8], 39⟩, ⟨18039006446095, 3, [2, 5, 9], 33⟩, ⟨18039014736423, 2, [1, 4, 5, 9], 25⟩, ⟨18039031513639, 2, [0, 3, 5, 8, 9], 24⟩, ⟨17764187161127, 3, [9], 29⟩,
  ⟨18041145442855, 2, [0, 5, 7, 9], 22⟩, ⟨18043292926503, 2, [0, 1, 3, 5, 7], 21⟩, ⟨18047587893799, 3, [0, 7, 9], 23⟩, ⟨17901559007895, 2, [0, 2, 3, 5, 9], 31⟩, ⟨17901571687063, 3, [0, 3, 8, 9], 41⟩, ⟨18038997959335, 2, [0, 1, 3, 5, 9], 30⟩,
  ⟨18038998090295, 3, [0, 5, 7, 8], 36⟩, ⟨18038998091279, 3, [2, 5, 7, 8], 37⟩, ⟨18038998092311, 3, [0, 3, 7, 8], 36⟩, ⟨18038998094359, 3, [0, 3, 7, 8], 39⟩, ⟨18039006478871, 3, [0, 5, 8, 9], 23⟩, ⟨18039006708247, 3, [0, 5, 8, 9], 35⟩,
  ⟨18039002153511, 3, [0, 5, 8, 9], 22⟩, ⟨18039006609959, 3, [0, 5, 7, 8], 31⟩, ⟨18039002157607, 3, [0, 3, 8, 9], 34⟩, ⟨18039002155559, 3, [0, 3, 8, 9], 34⟩
]

private theorem localIndexSound660 : checkSeedIndex localPlan660 localIndex660 = true :=
  index_of_summary_map localPlan660 (by decide +kernel)

private def localTags660 : Array Nat :=
  #[
  1724076484021246247956089747778181889658148044409602058, 395677231474247517562602538098010692099920796706644951059, 2490341791983227017628437837893593660504346621139554338, 396347690966091157249237512383274616594848402879434194975,
  478910702594044571028272169933456092104458081572950048, 676466354962933651730096976029937705808442735674851374, 4405931987586821145281919519660454820447264922732265480, 6806448518337285764086995671126568102664995371326378009,
  383128361378856104067888505717995086520745474056978438, 396156143547131743811570327856839205607509520898168061957, 383128269899792572162281987528270041691249124619522054, 393378442856128926978885293973790999153545883301001953285,
  670475568406283484678831544202909165864312973033668616, 4405931987586821145292306965622807060530459641515278344, 293332239837125345415913432346947738750034591135567898, 4405931987586821123977600911282505757577641331064635396,
  287354697293002426776801237918781170841524037740924953, 383128269899792550894314210847397702655107591729119236, 392612205316229744611225078509151209164874068808442970117, 287354606081592754635036134512415063362446343610236936,
  392803786167461414639464752480933878373542610494994841604, 1149387734443497452102195072382004544279959048995475457, 383128362025566825670112279045399052983908725575581702, 393570036860897633730449762396935400832187245738117169157,
  383128269899792572188242521080576157022621225388806153, 393378435548576138833973641709083764154033076788377026565, 574703369167191508772254809792310097177600673995489288, 478910702595437006484098427337873193154176755446579207,
  392516425806449564633679130646780607736025043101604642862, 478910702594044549739854257627680753222963608842141699, 9488304022661085976837778512151734771954180998989021230, 149
]

private theorem localCoverage660 :
    indexedCliqueCoverage localPlan660 localIndex660 18039010673159 35113771401215 localTags660 = true := by decide +kernel

theorem localCovered660 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18039010673159 x) (upper : packedSubset x 35113771401215)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan660 localIndex660 localIndexSound660
    localCoverage660 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows660 kept (equal rfl ▸ correct) noClique

private def localKeys661 : List Nat := []

private def localRows661 : List LiftReceipt := []

private theorem alignedRows661 :
    localRows661.map (fun row => row.record.core) = localKeys661 := by rfl

private def localPlan661 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  
]
  ears := #[]
  accepted := localKeys661.contains
  exactCore := true

private def localIndex661 : Array (CliqueSeedSummary 10) :=
  #[
  
]

private theorem localIndexSound661 : checkSeedIndex localPlan661 localIndex661 = true :=
  index_of_summary_map localPlan661 (by decide +kernel)

private def localTags661 : Array Nat :=
  #[
  1056564903953
]

private theorem localCoverage661 :
    indexedCliqueCoverage localPlan661 localIndex661 18039010607623 35113771466751 localTags661 = true := by decide +kernel

theorem localCovered661 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18039010607623 x) (upper : packedSubset x 35113771466751)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan661 localIndex661 localIndexSound661
    localCoverage661 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows661 kept (equal rfl ▸ correct) noClique

private def localKeys662 : List Nat := [18039000023567, 18039000023631, 18039067132431, 18041147507215, 20238023279119, 20238023287375, 20238090387983, 26835093045775]

private def localRows662 : List LiftReceipt := [liftRows233[9]'(by decide), liftRows233[15]'(by decide), liftRows233[13]'(by decide), liftRows233[12]'(by decide), liftRows233[11]'(by decide), liftRows233[16]'(by decide), liftRows233[14]'(by decide), liftRows233[10]'(by decide)]

private theorem alignedRows662 :
    localRows662.map (fun row => row.record.core) = localKeys662 := by rfl

private def localPlan662 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch1[4]'(by decide), batch1[5]'(by decide), batch8[5]'(by decide), batch9[44]'(by decide), batch17[45]'(by decide), batch20[3]'(by decide),
  batch22[36]'(by decide), batch22[47]'(by decide), batch22[48]'(by decide), batch23[28]'(by decide), batch23[49]'(by decide), batch23[50]'(by decide),
  batch23[51]'(by decide), batch23[52]'(by decide), batch23[54]'(by decide), batch23[55]'(by decide), batch24[18]'(by decide), batch24[27]'(by decide),
  batch24[34]'(by decide), batch24[36]'(by decide), batch24[38]'(by decide), batch24[52]'(by decide), batch24[53]'(by decide), batch24[63]'(by decide),
  batch25[8]'(by decide), batch25[10]'(by decide), batch26[6]'(by decide), batch26[18]'(by decide), batch26[20]'(by decide), batch26[21]'(by decide),
  batch26[31]'(by decide), batch26[33]'(by decide), batch26[34]'(by decide), batch26[37]'(by decide), batch26[47]'(by decide), batch26[54]'(by decide),
  batch26[55]'(by decide), batch26[58]'(by decide), batch26[62]'(by decide), batch26[63]'(by decide), batch27[2]'(by decide), batch27[9]'(by decide),
  batch27[13]'(by decide), batch27[14]'(by decide), batch27[15]'(by decide), batch30[18]'(by decide), batch32[63]'(by decide), batch34[25]'(by decide),
  batch36[2]'(by decide), batch36[9]'(by decide), batch36[11]'(by decide), batch37[22]'(by decide), batch38[5]'(by decide), batch38[9]'(by decide),
  batch38[11]'(by decide), batch38[12]'(by decide), batch40[13]'(by decide), batch40[24]'(by decide), batch65[32]'(by decide), batch65[42]'(by decide),
  batch65[51]'(by decide), batch65[53]'(by decide), batch65[54]'(by decide), batch67[4]'(by decide), batch67[10]'(by decide), batch67[18]'(by decide),
  batch67[20]'(by decide), batch69[41]'(by decide), batch69[46]'(by decide), batch70[25]'(by decide), batch70[32]'(by decide), batch70[49]'(by decide),
  batch71[3]'(by decide), batch71[10]'(by decide), batch73[46]'(by decide), batch74[2]'(by decide), batch74[4]'(by decide), batch74[6]'(by decide),
  batch74[8]'(by decide), batch74[14]'(by decide), batch74[21]'(by decide), batch74[43]'(by decide), batch74[46]'(by decide), batch74[52]'(by decide),
  batch76[57]'(by decide), batch77[5]'(by decide), batch77[8]'(by decide), batch77[13]'(by decide), batch77[18]'(by decide), batch77[24]'(by decide),
  batch77[39]'(by decide), batch77[47]'(by decide), batch78[18]'(by decide), batch79[24]'(by decide), batch79[33]'(by decide), batch80[47]'(by decide),
  batch87[7]'(by decide), batch87[15]'(by decide), batch88[25]'(by decide), batch88[29]'(by decide), batch88[32]'(by decide), batch95[63]'(by decide),
  batch96[10]'(by decide), batch98[7]'(by decide), batch98[47]'(by decide)
]
  ears := #[]
  accepted := localKeys662.contains
  exactCore := true

private def localIndex662 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨18039000023575, 3, [0, 6, 8, 9], 32⟩, ⟨18039000023591, 3, [0, 6, 8, 9], 32⟩, ⟨17901592535567, 2, [0, 1, 3, 4, 6], 24⟩, ⟨17901626343951, 2, [0, 1, 4, 5, 6], 23⟩, ⟨17905853948431, 3, [0, 1, 4, 7], 22⟩, ⟨17910149431823, 3, [5, 6, 7, 9], 25⟩,
  ⟨18038997926735, 3, [1, 2, 8, 9], 35⟩, ⟨18038997930639, 3, [2, 4, 9], 33⟩, ⟨18038997930767, 3, [2, 4, 8], 33⟩, ⟨18038998188623, 2, [0, 1, 2, 3, 5], 27⟩, ⟨18038998712847, 2, [0, 1, 2, 3, 5], 26⟩, ⟨18039000023823, 3, [3, 5, 8], 30⟩,
  ⟨18039000027663, 3, [2, 4, 6], 35⟩, ⟨18039000031759, 3, [2, 4, 8], 15⟩, ⟨18039000285711, 3, [2, 5, 8], 21⟩, ⟨18039000547855, 3, [2, 3, 8], 15⟩, ⟨18039014703695, 3, [1, 2, 8, 9], 40⟩, ⟨18039014711823, 3, [0, 2, 4, 6], 26⟩,
  ⟨18039014965775, 3, [2, 4, 8], 26⟩, ⟨18039015227919, 3, [2, 5, 8], 26⟩, ⟨18039016800783, 3, [2, 6, 8], 15⟩, ⟨18039032005135, 3, [0, 1, 2, 3], 30⟩, ⟨18039033577999, 3, [2, 3, 8], 15⟩, ⟨18039065043471, 2, [0, 1, 2, 3, 4], 23⟩,
  ⟨18039081812495, 3, [2, 6, 8], 24⟩, ⟨18039098589711, 3, [1, 2, 8, 9], 30⟩, ⟨18041145410127, 3, [2, 3, 5, 9], 24⟩, ⟨18041145934351, 3, [2, 5, 7], 26⟩, ⟨18041178964495, 3, [2, 6, 9], 21⟩, ⟨18041212518927, 3, [2, 4, 6], 26⟩,
  ⟨18043293155855, 2, [1, 2, 7, 8, 9], 21⟩, ⟨18043293417999, 3, [2, 3, 5], 24⟩, ⟨18043294990863, 3, [2, 3, 5], 15⟩, ⟨18043326448143, 3, [2, 3, 5], 24⟩, ⟨18047587869199, 2, [0, 1, 2, 3, 4], 20⟩, ⟨18047589958159, 3, [2, 3, 6], 19⟩,
  ⟨18047604638223, 2, [0, 1, 2, 3, 4], 20⟩, ⟨18047654969871, 2, [1, 2, 6, 8, 9], 20⟩, ⟨18049735344655, 3, [2, 4, 7], 21⟩, ⟨18051882828303, 3, [2, 7, 9], 21⟩, ⟨18056177795663, 2, [1, 2, 7, 8, 9], 19⟩, ⟨18056177803791, 2, [1, 2, 4, 7], 19⟩,
  ⟨18056178057743, 2, [1, 2, 7, 8, 9], 19⟩, ⟨18056178319887, 2, [1, 2, 7, 8, 9], 19⟩, ⟨17918740939279, 3, [1, 3, 7, 9], 21⟩, ⟨18451316883983, 3, [1, 6, 8], 17⟩, ⟨19138511651343, 3, [2, 3, 8], 15⟩, ⟨20100615782927, 3, [1, 2, 8, 9], 18⟩,
  ⟨20100582752783, 3, [1, 5, 7], 17⟩, ⟨20240168665615, 3, [2, 4, 8], 19⟩, ⟨20242316149263, 3, [2, 3, 7], 21⟩, ⟨22299672592911, 2, [1, 2, 6, 7, 8], 15⟩, ⟨22437044437583, 3, [1, 2, 7, 8], 17⟩, ⟨22437044445711, 2, [0, 1, 2, 3, 4], 15⟩,
  ⟨22437044961807, 3, [1, 2, 7, 8], 17⟩, ⟨22437046534671, 3, [2, 3, 8], 17⟩, ⟨26835090956815, 2, [0, 1, 2, 3, 4], 14⟩, ⟨26699799478799, 3, [1, 4, 8], 17⟩, ⟨17901559505487, 2, [3, 4, 5, 6, 7], 27⟩, ⟨18039000023823, 3, [2, 3, 5], 35⟩,
  ⟨18039000293903, 3, [2, 4, 8], 28⟩, ⟨18039000547919, 3, [1, 2, 8, 9], 27⟩, ⟨18039000556047, 3, [2, 5, 8], 33⟩, ⟨18039033578063, 3, [1, 2, 8, 9], 27⟩, ⟨18039048258063, 3, [0, 2, 3, 6], 30⟩, ⟨18039067132495, 2, [1, 2, 3, 6, 8], 24⟩,
  ⟨18039067656719, 3, [2, 6, 8], 24⟩, ⟨18041147515399, 3, [2, 4, 6], 26⟩, ⟨18041164284431, 3, [2, 6, 8], 17⟩, ⟨17905872814607, 3, [5, 6, 9], 24⟩, ⟨18043360002575, 3, [2, 3, 6], 26⟩, ⟨17908003521039, 3, [1, 6, 7, 9], 31⟩,
  ⟨18047589958223, 3, [2, 3, 6], 26⟩, ⟨18047623512591, 3, [2, 3, 6], 23⟩, ⟨18588753748551, 3, [0, 2, 3, 8], 24⟩, ⟨18451316884047, 3, [1, 6, 8], 19⟩, ⟨18451316892175, 2, [1, 2, 4, 6, 8], 19⟩, ⟨18451317408271, 2, [1, 2, 5, 6, 8], 19⟩,
  ⟨18451333661199, 3, [1, 6, 8], 26⟩, ⟨18451350438415, 3, [5, 6, 8], 20⟩, ⟨18451383992847, 3, [1, 6, 8], 35⟩, ⟨18590903321095, 3, [0, 2, 4, 8], 24⟩, ⟨18593048707663, 3, [0, 2, 3, 5], 33⟩, ⟨18455611851279, 2, [1, 2, 6, 7, 8], 19⟩,
  ⟨19138509562383, 3, [0, 2, 4, 8], 24⟩, ⟨19138511651407, 3, [2, 3, 8], 24⟩, ⟨19138512175631, 3, [2, 3, 8], 19⟩, ⟨19001089475087, 3, [1, 6, 8], 24⟩, ⟨19138545205775, 3, [2, 5, 8], 18⟩, ⟨19138578760207, 3, [2, 3, 8], 19⟩,
  ⟨19140659134983, 3, [2, 5, 8], 21⟩, ⟨19005367665167, 3, [1, 3, 5], 23⟩, ⟨19550828511759, 3, [1, 6, 8], 19⟩, ⟨20238023279183, 3, [2, 3, 8], 15⟩, ⟨20238040056335, 3, [2, 6, 8], 33⟩, ⟨21337534906895, 3, [2, 3, 8], 19⟩,
  ⟨26835093045839, 3, [2, 3, 8], 15⟩, ⟨26835160154639, 3, [1, 2, 9], 15⟩, ⟨29034114204239, 3, [1, 2, 3, 8], 22⟩, ⟨28896677347855, 3, [1, 3, 8], 15⟩, ⟨28896742359567, 3, [1, 2, 6, 8], 17⟩, ⟨18043294999047, 3, [2, 3, 6], 26⟩,
  ⟨18047588123151, 3, [2, 4, 7], 25⟩, ⟨26701946962447, 3, [1, 2, 5, 8], 22⟩, ⟨18039000027671, 2, [0, 4, 6, 8, 9], 33⟩
]

private theorem localIndexSound662 : checkSeedIndex localPlan662 localIndex662 = true :=
  index_of_summary_map localPlan662 (by decide +kernel)

private def localTags662 : Array Nat :=
  #[
  389110287289148324337352225112491389660244115211419659, 3735507572652208823695905100241729135252973076922302469, 397592942883810793484776643546405571168471274492055322664, 396539258663072190187672153896650669039812870328015257641,
  396539328907765778922011991092221698176756248769672118305, 397592881500742025586853753363886200829843151169907593255, 3831295851486814617343983049949580183363630039001862193, 400849425848598008615285947053508992824880027001854492713,
  3831295851486814617343983044943418198326072123570524240, 3160818913169485942674549382238224659796180138822598697, 3831295851486814617343983044943342566662703523278950428, 3160818913972300179374075661380991799664065410654404649,
  394623689019433952188929243848536446397826935158510911522, 4022860717232131899340382847367440085295850725666459712, 394144714011503786608263823214904480611224258598820777999, 402094524307152954724776112893027664125990687007309299731,
  3256601254609073616853695117942804673007447944087146526, 2490341791983227017628762123730240276060678597078814734, 4118643241673034253927935457068979731795472477663002655, 393953124299405522781431254291385227700763891023149010957,
  393372455083364642123747428870637681327807234370143260734, 392324931001061254440003849791390285170961386470088642560, 1724076483106915375781170383304541175501161511608909831, 4022860717232131899340382847367440085295850725666455571,
  396156193330402404269795882406819291671274811728715513899, 397113969429307332781875390592845022068015186832473002056, 1819864853353688590671617295518246214072426105838637141, 4118643150060188369397556847851211903877053527262560280,
  395581456349775092057927613468071474034005505291658465293, 478910702595435645292321760141019180262487996461879397, 383128269899792550894314205948754723707573631824494638, 393091092634173168278663777932379295324763815134404411397,
  4405931987586821145240380510937861865633569103553953800, 393474216519389640493253364689166796987866846552054042625, 4405931987586821123977925350605583614339380643220422659, 478910702594044549739530051089238109077067716886532097,
  772245864497796925033034960381984109865472524579569710, 293346853983755980407724329136843353962630205730586669, 34709035079933141731811146052755437977604
]

private theorem localCoverage662 :
    indexedCliqueCoverage localPlan662 localIndex662 18039000023559 35113760750591 localTags662 = true := by decide +kernel

theorem localCovered662 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18039000023559 x) (upper : packedSubset x 35113760750591)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan662 localIndex662 localIndexSound662
    localCoverage662 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows662 kept (equal rfl ▸ correct) noClique

private def localKeys663 : List Nat := [18039000024591, 20238023280143]

private def localRows663 : List LiftReceipt := [liftRows233[17]'(by decide), liftRows233[18]'(by decide)]

private theorem alignedRows663 :
    localRows663.map (fun row => row.record.core) = localKeys663 := by rfl

private def localPlan663 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch1[4]'(by decide), batch1[5]'(by decide), batch9[44]'(by decide), batch22[34]'(by decide), batch22[36]'(by decide), batch22[39]'(by decide),
  batch22[42]'(by decide), batch22[47]'(by decide), batch22[48]'(by decide), batch23[41]'(by decide), batch23[51]'(by decide), batch23[54]'(by decide),
  batch24[22]'(by decide), batch24[43]'(by decide), batch25[10]'(by decide), batch26[9]'(by decide), batch26[31]'(by decide), batch26[37]'(by decide),
  batch26[54]'(by decide), batch27[5]'(by decide), batch38[12]'(by decide), batch40[11]'(by decide), batch65[42]'(by decide), batch65[43]'(by decide),
  batch65[44]'(by decide), batch67[19]'(by decide), batch70[17]'(by decide), batch71[8]'(by decide), batch74[3]'(by decide), batch77[6]'(by decide),
  batch96[10]'(by decide)
]
  ears := #[]
  accepted := localKeys663.contains
  exactCore := true

private def localIndex663 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨18039000023575, 3, [0, 6, 8, 9], 32⟩, ⟨18039000023591, 3, [0, 6, 8, 9], 32⟩, ⟨17901626343951, 2, [0, 1, 4, 5, 6], 23⟩, ⟨18038997926687, 3, [1, 2, 8], 33⟩, ⟨18038997926735, 3, [1, 2, 8, 9], 35⟩, ⟨18038997927511, 2, [0, 2, 3, 8], 30⟩,
  ⟨18038997927703, 2, [0, 3, 4, 8, 9], 30⟩, ⟨18038997930639, 3, [2, 4, 9], 33⟩, ⟨18038997930767, 3, [2, 4, 8], 33⟩, ⟨18038998451727, 2, [1, 2, 3, 4, 5], 26⟩, ⟨18039000027663, 3, [2, 4, 6], 35⟩, ⟨18039000285711, 3, [2, 5, 8], 21⟩,
  ⟨18039014704655, 2, [1, 2, 3, 4, 6], 25⟩, ⟨18039031481871, 3, [2, 3, 8], 19⟩, ⟨18039098589711, 3, [1, 2, 8, 9], 30⟩, ⟨18041145411087, 3, [2, 6, 7], 25⟩, ⟨18043293155855, 2, [1, 2, 7, 8, 9], 21⟩, ⟨18043326448143, 3, [2, 3, 5], 24⟩,
  ⟨18047589958159, 3, [2, 3, 6], 19⟩, ⟨18056177796623, 2, [1, 2, 7, 8, 9], 19⟩, ⟨22437046534671, 3, [2, 3, 8], 17⟩, ⟨26835090949647, 3, [1, 2, 3, 4], 17⟩, ⟨18039000023823, 3, [2, 3, 5], 35⟩, ⟨18039000024655, 3, [1, 2, 3], 33⟩,
  ⟨18039000032783, 3, [1, 2, 4], 33⟩, ⟨18039067133455, 2, [1, 2, 3, 6, 8], 24⟩, ⟨17905856038415, 3, [1, 3, 9], 23⟩, ⟨18047621416463, 3, [2, 3, 6], 23⟩, ⟨18451316885007, 3, [3, 4, 8], 20⟩, ⟨19138511652367, 3, [2, 3, 8], 21⟩,
  ⟨18047588123151, 3, [2, 4, 7], 25⟩
]

private theorem localIndexSound663 : checkSeedIndex localPlan663 localIndex663 = true :=
  index_of_summary_map localPlan663 (by decide +kernel)

private def localTags663 : Array Nat :=
  #[
  389110287289148324337352225112491389660244115211419659, 3735507572652208823695905100241729135252973076922302469, 394240494891038949796690136769031958045809474466556215336, 2496328193834276222200699462301156133552120363885531165,
  393665800384880635839819024272784738360226898218506518559, 393857384249878235663385227970083321769676699697263742988, 393761582817909395954053847606593571144169430178301349903, 392324846234901528429557732146512212563262427811482963970,
  389110287289148324337352225112492072190073884126871556, 394521826739014058767516189141000413214370601440567824406, 574789595444495093473127649180725464432047081241382912, 478910702595439048110798033875475843358147461633277959,
  392995311662869050225016381243182325369139193525890514990, 478910702594044549739854891460233997980238436922294275, 392803751091422118697794715587554521719365420489268854830, 1604879400838229200906
]

private theorem localCoverage663 :
    indexedCliqueCoverage localPlan663 localIndex663 18039000024583 35113760751615 localTags663 = true := by decide +kernel

theorem localCovered663 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18039000024583 x) (upper : packedSubset x 35113760751615)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan663 localIndex663 localIndexSound663
    localCoverage663 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows663 kept (equal rfl ▸ correct) noClique

private def localKeys664 : List Nat := []

private def localRows664 : List LiftReceipt := []

private theorem alignedRows664 :
    localRows664.map (fun row => row.record.core) = localKeys664 := by rfl

private def localPlan664 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch1[4]'(by decide), batch1[5]'(by decide), batch22[36]'(by decide), batch22[39]'(by decide), batch22[40]'(by decide), batch22[42]'(by decide),
  batch22[43]'(by decide), batch22[47]'(by decide), batch22[48]'(by decide), batch23[10]'(by decide), batch23[11]'(by decide), batch23[18]'(by decide),
  batch23[20]'(by decide), batch23[21]'(by decide), batch23[22]'(by decide), batch23[37]'(by decide), batch23[47]'(by decide), batch23[53]'(by decide),
  batch43[60]'(by decide), batch43[61]'(by decide), batch64[48]'(by decide), batch64[52]'(by decide), batch64[57]'(by decide), batch64[59]'(by decide),
  batch65[48]'(by decide), batch65[49]'(by decide), batch65[50]'(by decide), batch94[22]'(by decide), batch94[23]'(by decide)
]
  ears := #[]
  accepted := localKeys664.contains
  exactCore := true

private def localIndex664 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨18039000023575, 3, [0, 6, 8, 9], 32⟩, ⟨18039000023591, 3, [0, 6, 8, 9], 32⟩, ⟨18038997926735, 3, [1, 2, 8, 9], 35⟩, ⟨18038997927511, 2, [0, 2, 3, 8], 30⟩, ⟨18038997927527, 2, [0, 1, 3, 8], 29⟩, ⟨18038997927703, 2, [0, 3, 4, 8, 9], 30⟩,
  ⟨18038997927719, 2, [0, 3, 4, 8, 9], 29⟩, ⟨18038997930639, 3, [2, 4, 9], 33⟩, ⟨18038997930767, 3, [2, 4, 8], 33⟩, ⟨18038998057551, 3, [0, 2, 3, 7], 31⟩, ⟨18038998057559, 2, [0, 2, 3, 5, 9], 30⟩, ⟨18038998058519, 2, [0, 3, 4, 9], 30⟩,
  ⟨18038998059535, 2, [4, 5, 8, 9], 31⟩, ⟨18038998061583, 2, [2, 4, 8, 9], 31⟩, ⟨18038998065679, 2, [2, 4, 5, 9], 28⟩, ⟨18038998319631, 3, [5, 7, 8], 32⟩, ⟨18038998581775, 3, [5, 7, 8], 30⟩, ⟨18039000154639, 3, [2, 3, 7], 26⟩,
  ⟨17901561201303, 3, [3, 8, 9], 33⟩, ⟨17901561203223, 2, [0, 3, 4, 8, 9], 31⟩, ⟨18038997926607, 3, [1, 2, 8, 9], 35⟩, ⟨18038998058575, 2, [1, 2, 5, 8, 9], 32⟩, ⟨18038998059687, 3, [0, 3, 4, 9], 43⟩, ⟨18038998059815, 3, [0, 3, 4, 9], 33⟩,
  ⟨18039000154767, 3, [2, 5, 9], 32⟩, ⟨18039000154895, 3, [2, 5, 9], 32⟩, ⟨18039000155663, 3, [2, 7, 8], 32⟩, ⟨18039000154895, 3, [2, 5, 7], 37⟩, ⟨18039000154767, 3, [2, 5, 7], 37⟩
]

private theorem localIndexSound664 : checkSeedIndex localPlan664 localIndex664 = true :=
  index_of_summary_map localPlan664 (by decide +kernel)

private def localTags664 : Array Nat :=
  #[
  392324846234901528429557732141570048364336556639460720650, 293329315986413199549018605235408382267134806067576836, 392414706662158488102056171338022846182903070339417571332, 287354606082961030022037618741039810996803481443504128,
  4405931987586821145204035141033522031395511067845394436, 6806464594676882275654044824004319114606446293444202497, 383128361356540045908423894277396962592768362849697798, 392324846234901528429557732141570123941798276827183972357,
  383128269899792572198628540876765775186622430820110343, 392516421421364833265808579834046256562183728596620541957, 670475568406283484715178018324451310914963314865012744, 4405931987586821145266341995230536003776221585200054280,
  293346853983755980407724329136843353962647819653222401, 4405931987586821123977600911294595126447215190651240452, 287354697315303852415450578332407952778655398126161921, 383128269899792550894314210860695923557601260628934660,
  393474244287920749780408810559178694230045873377668628485, 287354606081592754686957439257993507312076675491233800, 393282688100978730245895899519561982837100153048840601604, 1149387734443501195234192449313289236750280499460050946,
  383128361646449733489321995117361300137197062427443206, 392324846234901528429557732141570124292286414227665453061, 383128269899792572271319666930140676549660663357837340, 392516411190853371949488152408252427695776543594769154053,
  766258001078234398110654695769570235087614316395036680, 392414706662158488102056496252687094052767664500751204355, 383128361356543789014460024600495059713450112568856581, 392414706662158488102056171333049325600817302193197416453,
  9679883503355865825198210706357317364852194768849801219, 293346853983755980407724329136843353962630205724295180, 392414706662158488102056171338007130239481800528694149124, 287354606082955925812495685097574569842032454285398027,
  392612193533318794583208676825171900830762372704200097796, 373668646914
]

private theorem localCoverage664 :
    indexedCliqueCoverage localPlan664 localIndex664 18039000154631 35113760882687 localTags664 = true := by decide +kernel

theorem localCovered664 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18039000154631 x) (upper : packedSubset x 35113760882687)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan664 localIndex664 localIndexSound664
    localCoverage664 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows664 kept (equal rfl ▸ correct) noClique

private def localKeys665 : List Nat := []

private def localRows665 : List LiftReceipt := []

private theorem alignedRows665 :
    localRows665.map (fun row => row.record.core) = localKeys665 := by rfl

private def localPlan665 : CliqueBoxPlan 3 7 7 8 where
  first := 0
  last := 6
  spine := 7
  seeds := #[
  batch1[4]'(by decide), batch1[5]'(by decide), batch2[7]'(by decide), batch2[11]'(by decide), batch2[26]'(by decide), batch7[18]'(by decide),
  batch22[36]'(by decide), batch22[40]'(by decide), batch22[42]'(by decide), batch22[43]'(by decide), batch23[18]'(by decide), batch23[21]'(by decide),
  batch23[22]'(by decide), batch23[37]'(by decide), batch23[47]'(by decide), batch23[53]'(by decide), batch41[61]'(by decide), batch43[58]'(by decide),
  batch64[38]'(by decide), batch64[52]'(by decide), batch64[62]'(by decide), batch64[63]'(by decide), batch65[14]'(by decide), batch94[22]'(by decide),
  batch94[24]'(by decide), batch98[46]'(by decide)
]
  ears := #[]
  accepted := localKeys665.contains
  exactCore := true

private def localIndex665 : Array (CliqueSeedSummary 10) :=
  #[
  ⟨18039000023575, 3, [0, 6, 8, 9], 32⟩, ⟨18039000023591, 3, [0, 6, 8, 9], 32⟩, ⟨17901559038807, 3, [0, 1, 3, 5], 37⟩, ⟨17901559039575, 3, [0, 4, 9], 33⟩, ⟨17901559042647, 3, [0, 2, 3, 9], 39⟩, ⟨17901575946767, 3, [4, 5, 8], 32⟩,
  ⟨18038997926735, 3, [1, 2, 8, 9], 35⟩, ⟨18038997927527, 2, [0, 1, 3, 8], 29⟩, ⟨18038997927703, 2, [0, 3, 4, 8, 9], 30⟩, ⟨18038997927719, 2, [0, 3, 4, 8, 9], 29⟩, ⟨18038998058519, 2, [0, 3, 4, 9], 30⟩, ⟨18038998061583, 2, [2, 4, 8, 9], 31⟩,
  ⟨18038998065679, 2, [2, 4, 5, 9], 28⟩, ⟨18038998319631, 3, [5, 7, 8], 32⟩, ⟨18038998581775, 3, [5, 7, 8], 30⟩, ⟨18039000154639, 3, [2, 3, 7], 26⟩, ⟨17901559173783, 3, [0, 3, 5, 9], 33⟩, ⟨17901561135767, 3, [0, 3, 8, 9], 46⟩,
  ⟨18038997927591, 2, [0, 3, 4, 8, 9], 30⟩, ⟨18038998058575, 2, [1, 2, 5, 8, 9], 32⟩, ⟨18038998061735, 3, [0, 1, 3, 9], 43⟩, ⟨18038998061847, 3, [0, 3, 4, 9], 43⟩, ⟨18038998123087, 3, [2, 5, 7, 8], 35⟩, ⟨18039000154895, 3, [2, 5, 7], 37⟩,
  ⟨18039000221199, 3, [2, 5, 7, 8], 48⟩, ⟨18038998057575, 3, [0, 3, 8, 9], 35⟩
]

private theorem localIndexSound665 : checkSeedIndex localPlan665 localIndex665 = true :=
  index_of_summary_map localPlan665 (by decide +kernel)

private def localTags665 : Array Nat :=
  #[
  4405931987586821123977600906335505744693709049969836049, 393570017951807267408255927166124204249109599098608029697, 4310155492556574351951585401189585009757386816262049804, 478910702594044549739855921439644867432388073915416579,
  772242941539123753624259799295390113847544685493551150, 393378435548085522439605967999969902663890657760172769325, 4405931987586821123977925746771783627872975823609004035, 766258092534965878611513515787274289394658419768561665,
  394713449973457321389594016634961068502945556513637531651, 1149475513856222847317095336204120403542686961938862082, 392414706662158488102056171333049249912675399012432871469, 287408681665841657540612469335810799270993356014489600,
  4405931987586821123977600911307893125997787174291177476, 4310155492177462364172452430811613691642762593776635905, 293345392705126101490112356867367820406094164851556423, 394042983174328495014061915054353124876599580237781860356,
  287354606082955585545705892419203132146029292136632330, 4405931987586821123977608358740662283222606172534407172, 11884278779022922672841316110343
]

private theorem localCoverage665 :
    indexedCliqueCoverage localPlan665 localIndex665 18039000089095 35113760948223 localTags665 = true := by decide +kernel

theorem localCovered665 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 10 → Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 18039000089095 x) (upper : packedSubset x 35113760948223)
    (correct : ∀ i j, packedGraph x i j = true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 3 7 7 x)
    (present : earEndsPresent (q:=3) x (0 : Fin 7) 6 = true)
    (noClique : ¬G.ContainsClique 4)
    (absent : NoEarAtLengths G (fun i : Fin 3 => f (i.castAdd 7)) 7 8) : False := by
  obtain ⟨t, _, kept, equal⟩ := indexedCliqueCoverage_sound localPlan665 localIndex665 localIndexSound665
    localCoverage665 h (by decide) F lower upper correct sorted present noClique absent
  exact local_receipt_excludes h F alignedRows665 kept (equal rfl ▸ correct) noClique


end RamseyC11.CliqueProfiles.Ear3Length8
end
