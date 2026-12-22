module
import all C14SevenGrid
/-! Each path witness and every contact cover is independently verified by the kernel. -/
namespace Erdos556External.C14Seven
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000


private def mask0 : Nat := 5419340707410419312881869485988231838228527523169942130307656311939187148034415440103505083686219588177136357821977607620550658
private def data0 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,65,65,0,0,0,0,0,0,0,0,0,0,0,0,13379,13379,0,0,0,0,0,0,0,0,0,0,0,144452,144452,0,0,0,0,0,0,0,0,0,0,0,0,14038086,14038086,0,0,0,0,0,0,0,0,0,0,0,131478599,131478599,0,0,0,0,9,9,0,0,0,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0,0,0,0,0,1674,1674,0,0,0,0,0,0,0,0,0,0,0,18059,18059,0,0,0,0,0,0,0,0,0,0,0,0,1754765,1754765,0,0,0,0,0,0,0,0,0,0,0,16434830,16434830,0,0,0,0,0,0,0,667,667,0,0,0,0,0,0,0,0,0,666,666,0,0,0,0,0,0,0,0,0,24,0,0,0,0,0,0,0,0,0,0,0,281,281,0,0,0,0,0,0,0,0,0,0,0,0,27419,27419,0,0,0,0,0,0,0,0,0,0,0,256796,256796,0,0,0,0,0,0,0,0,0,0,5348,5348,0,0,0,0,0,0,0,0,0,5347,5347,0,0,0,0,0,0,0,0,225,225,0,0,0,0,0,0,0,0,0,0,32,0,0,0,0,0,0,0,0,0,0,0,0,3426,3426,0,0,0,0,0,0,0,0,0,0,0,32099,32099,0,0,0,0,0,0,0,0,0,0,0,0,0,342390,342390,0,0,0,0,0,0,0,0,0,342389,342389,0,0,0,0,0,0,0,0,14707,14707,0,0,0,0,0,0,0,0,0,2418,2418,0,0,0,0,0,0,0,0,0,48,0,0,0,0,0,0,0,0,0,0,0,497,497,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2739135,2739135,0,0,0,0,0,0,0,0,0,2739134,2739134,0,0,0,0,0,0,0,0,117692,117692,0,0,0,0,0,0,0,0,0,19387,19387,0,0,0,0,0,0,0,0,441,441,0,0,0,0,0,0,0,0,0,0,56,0,0,0,0,0,0,0,0,0,0]
private theorem audit0 : audited 0 mask0 data0 := by decide +kernel
private theorem amount0 : 13+inside 0≤23 := by decide +kernel

private def groups0_0 : C13ChordCover.Certificate Cell := (.cover [[0],[66],[24,37,64,51],[36,5,15,4],[47,6,19,33],[23,22,32,43],[11,63,10,21,42,31],[69,70,2,29],[59,17,44,58],[3,16,57,71,30],[9,61,20,62],[48,7,18,49],[8,50,60]])
private theorem check0_0 :
    C13ChordCover.checked (conflict mask0) (pool mask0 0) 13 groups0_0 = true := by decide +kernel
private theorem budget0_0 : budgeted 0 0 :=
  ⟨mask0,data0,13,groups0_0,audit0,check0_0,amount0⟩

private def groups0_1 : C13ChordCover.Certificate Cell := (.cover [[1],[67],[70,71,3,16,43,30],[58,59,44,4,17,31],[45,5,32,18],[25,24,38,65,52],[37,36,64,51],[11,63,21,22],[23,10,9],[33,34,6,19],[20,61,62],[48,7,49],[8,50,60]])
private theorem check0_1 :
    C13ChordCover.checked (conflict mask0) (pool mask0 1) 13 groups0_1 = true := by decide +kernel
private theorem budget0_1 : budgeted 0 1 :=
  ⟨mask0,data0,13,groups0_1,audit0,check0_1,amount0⟩

private def groups0_2 : C13ChordCover.Certificate Cell := (.cover [[2],[68],[4,17,31,44,71],[24,25,38,52,65],[35,45,46,66],[5,18,32,59],[8,19,50,60,61],[11,22,53,63,64],[9,10,23],[26,36,37],[7,39,48,49],[6,33,34],[20,21,51,62]])
private theorem check0_2 :
    C13ChordCover.checked (conflict mask0) (pool mask0 2) 13 groups0_2 = true := by decide +kernel
private theorem budget0_2 : budgeted 0 2 :=
  ⟨mask0,data0,13,groups0_2,audit0,check0_2,amount0⟩

private def groups0_3 : C13ChordCover.Certificate Cell := (.cover [[3],[69],[0,27,40,54,67],[10,11,21,52,63],[12,26,39,53,66],[5,25,36],[6,19,33,34,47],[22,23,32,64],[35,45,46],[48,61,62],[7,8,18,49,60],[37,38,65],[9,20,50,51]])
private theorem check0_3 :
    C13ChordCover.checked (conflict mask0) (pool mask0 3) 13 groups0_3 = true := by decide +kernel
private theorem budget0_3 : budgeted 0 3 :=
  ⟨mask0,data0,13,groups0_3,audit0,check0_3,amount0⟩

private def groups0_4 : C13ChordCover.Certificate Cell := (.cover [[4],[70],[1,0,68,55,28,41],[13,12,27,67,54,40],[26,66,39,53],[46,47,33,6,19],[34,35,7,20],[38,37,65,52],[48,62,49],[60,61,8,50],[9,23,10],[51,21],[11,22,63,64]])
private theorem check0_4 :
    C13ChordCover.checked (conflict mask0) (pool mask0 4) 13 groups0_4 = true := by decide +kernel
private theorem budget0_4 : budgeted 0 4 :=
  ⟨mask0,data0,13,groups0_4,audit0,check0_4,amount0⟩

private def groups0_5 : C13ChordCover.Certificate Cell := (.cover [[5],[71],[24,65,51,64],[23,22,9],[11,52,63,10,21,42],[62,61,20,41],[47,67,56],[2,1,69,29],[50,60,8,49,40],[35,34,66,55],[14,0,68,13,28],[7,48,38,27],[12,39,53,54]])
private theorem check0_5 :
    C13ChordCover.checked (conflict mask0) (pool mask0 5) 13 groups0_5 = true := by decide +kernel
private theorem budget0_5 : budgeted 0 5 :=
  ⟨mask0,data0,13,groups0_5,audit0,check0_5,amount0⟩
private theorem byFlag0 (i : Fin 6) : budgeted 0 i := by
  fin_cases i
  · exact budget0_0
  · exact budget0_1
  · exact budget0_2
  · exact budget0_3
  · exact budget0_4
  · exact budget0_5

private def mask1 : Nat := 5419371696930915050439858829784373521799376673824583731764200270110384926699514662494981079971724242065024829601621332571480066
private def data1 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,65,65,0,0,0,2739078,2739078,0,0,0,0,0,0,0,13379,13379,117636,0,0,0,0,0,0,0,0,0,19331,144452,144452,0,0,0,0,0,0,0,385,385,0,0,0,14038086,14038086,0,0,0,0,0,0,3970,3970,0,0,0,131478599,131478599,0,0,0,0,9,9,0,0,0,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0,0,0,0,0,1674,1674,0,941069,0,0,0,0,0,0,0,0,0,18059,154636,0,0,0,0,0,0,0,0,0,0,3082,0,1754765,1754765,0,0,0,0,0,0,0,0,31755,31755,0,16434830,16434830,0,0,0,0,0,0,0,667,667,27420,0,0,0,0,0,0,0,0,666,0,0,289565,289565,0,0,0,0,0,0,24,0,0,0,0,0,0,0,0,0,0,0,281,281,0,0,0,0,9896606,0,0,0,0,0,0,0,27419,197276,197276,0,0,0,0,0,0,0,0,0,0,256796,2032285,2032285,0,0,0,0,0,0,0,0,3427,5348,5348,0,0,0,0,0,0,0,0,0,5347,5347,0,0,0,0,0,0,0,0,225,225,0,0,0,6851942,6851942,0,0,0,0,0,32,0,0,0,0,0,0,0,0,0,0,0,0,3426,3426,0,1578213,0,0,0,0,0,0,0,0,0,32099,32099,0,16258278,16258278,0,0,0,0,0,49,49,0,0,0,342390,342390,0,0,0,0,0,0,562,0,0,342389,0,0,0,0,0,0,0,0,0,14707,14707,107060,0,0,0,0,0,0,0,0,2418,2418,0,1155637,0,0,0,0,0,0,0,48,0,0,0,0,0,0,0,0,0,0,0,497,497,0,0,0,0,0,0,0,0,0,0,0,442,442,0,0,0,2739135,0,0,0,0,0,0,0,4539,4539,0,2739134,2739134,0,0,0,0,0,0,0,0,117692,117692,856509,0,0,0,0,0,0,0,0,19387,19387,0,9245118,9245118,0,0,0,0,0,441,441,0,0,0,0,0,0,0,0,0,0,56,0,0,0,0,0,0,0,0,0,0]
private theorem audit1 : audited 1 mask1 data1 := by decide +kernel
private theorem amount1 : 11+inside 1≤23 := by decide +kernel

private def groups1_0 : C13ChordCover.Certificate Cell := (.cover [[0],[66],[47,7,6,20,64],[48,61,17],[37,5,51,32],[33,44,43,23],[60,2,16,30],[71,57,70],[10,31,42,11],[58,59,69]])
private theorem check1_0 :
    C13ChordCover.checked (conflict mask1) (pool mask1 0) 11 groups1_0 = true := by decide +kernel
private theorem budget1_0 : budgeted 1 0 :=
  ⟨mask1,data1,11,groups1_0,audit1,check1_0,amount1⟩

private def groups1_1 : C13ChordCover.Certificate Cell := (.cover [[1],[67],[6,34,17,7],[24,52,38,65],[33,32,18],[45,31,44,59],[11,58,43],[21,62],[49,60,3],[61,8],[70,71]])
private theorem check1_1 :
    C13ChordCover.checked (conflict mask1) (pool mask1 1) 11 groups1_1 = true := by decide +kernel
private theorem budget1_1 : budgeted 1 1 :=
  ⟨mask1,data1,11,groups1_1,audit1,check1_1,amount1⟩

private def groups1_2 : C13ChordCover.Certificate Cell := (.cover [[2],[68],[24,25,4,66,53],[36,50,63],[22,9,8],[71,19],[61,62,44],[59,32,45,18],[33,39,34],[7,35,46]])
private theorem check1_2 :
    C13ChordCover.checked (conflict mask1) (pool mask1 2) 11 groups1_2 = true := by decide +kernel
private theorem budget1_2 : budgeted 1 2 :=
  ⟨mask1,data1,11,groups1_2,audit1,check1_2,amount1⟩

private def groups1_3 : C13ChordCover.Certificate Cell := (.split 54 (.cover [[3],[69],[48,62],[46,19,63],[9,10,51]]) (.split 19 (.cover [[3],[69],[48,62],[12,51],[37,67],[10,23],[35,45]]) (.split 67 (.cover [[3],[8],[69],[48,62],[20,64,51],[33,34],[45,63]]) (.split 5 (.cover [[3],[48],[69],[0,40],[12,64],[10,9,20],[35,8],[47]]) (.split 64 (.cover [[3],[69],[25,26],[48,62],[0,40],[10,9],[8,35],[45]]) (.split 20 (.cover [[3],[8],[25],[37],[48],[69],[0,63],[12],[23,33],[45,46]]) (.cover [[3],[69],[25,26],[37,51],[48,62],[0,40],[12,63],[10,9,23],[8,35],[45,34],[33,46,47]])))))))
private theorem check1_3 :
    C13ChordCover.checked (conflict mask1) (pool mask1 3) 11 groups1_3 = true := by decide +kernel
private theorem budget1_3 : budgeted 1 3 :=
  ⟨mask1,data1,11,groups1_3,audit1,check1_3,amount1⟩

private def groups1_4 : C13ChordCover.Certificate Cell := (.cover [[4],[70],[60,49],[9,41,10,20],[48,38,27,6],[26,68,55],[0,1,63],[12,13,64],[11,21,52],[46,35],[34,47,65]])
private theorem check1_4 :
    C13ChordCover.checked (conflict mask1) (pool mask1 4) 11 groups1_4 = true := by decide +kernel
private theorem budget1_4 : budgeted 1 4 :=
  ⟨mask1,data1,11,groups1_4,audit1,check1_4,amount1⟩

private def groups1_5 : C13ChordCover.Certificate Cell := (.cover [[5],[71],[61,50,60],[10,42,11,21],[35,65,66],[22,53,64],[47,56,7,28],[49,39,0],[12,13,27],[2,1,48],[14,69]])
private theorem check1_5 :
    C13ChordCover.checked (conflict mask1) (pool mask1 5) 11 groups1_5 = true := by decide +kernel
private theorem budget1_5 : budgeted 1 5 :=
  ⟨mask1,data1,11,groups1_5,audit1,check1_5,amount1⟩
private theorem byFlag1 (i : Fin 6) : budgeted 1 i := by
  fin_cases i
  · exact budget1_0
  · exact budget1_1
  · exact budget1_2
  · exact budget1_3
  · exact budget1_4
  · exact budget1_5

private def mask2 : Nat := 5419356200909763903847839333096495181668089460722650340907919704711562694142109160580826742245672563015965459338336540510674946
private def data2 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,65,65,0,0,0,0,21913031,21913031,0,0,0,0,0,0,13379,13379,941509,941509,0,0,0,0,0,0,0,0,0,144452,144452,0,0,0,0,0,0,0,0,3522,3522,0,0,14038086,14038086,0,0,0,0,0,449,449,0,0,0,0,131478599,131478599,0,0,0,0,9,9,0,0,0,0,16434831,16434831,0,0,0,0,8,0,0,0,0,0,0,0,0,0,0,0,0,1674,1674,0,0,0,0,0,0,0,0,0,0,0,18059,18059,0,0,0,0,0,0,0,0,0,0,0,28171,0,0,0,0,0,0,0,0,0,3594,3594,0,0,16434830,16434830,0,0,0,0,0,0,0,667,667,256797,0,0,0,0,0,0,0,0,666,666,0,0,0,0,0,0,0,0,0,24,0,0,0,0,0,0,0,0,0,0,0,281,0,0,0,0,0,79397535,79397535,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,230044,230044,0,0,0,0,0,0,0,0,0,0,5348,5348,0,0,0,0,0,0,0,0,0,0,5347,0,0,0,0,0,0,0,0,225,225,0,0,0,0,0,54820199,0,0,0,0,32,0,0,0,0,0,0,0,0,0,0,0,0,3426,3426,0,0,0,0,0,0,0,0,0,0,0,32099,32099,1840357,1840357,0,0,0,0,0,0,0,498,498,0,0,342390,0,0,0,0,0,0,0,0,0,0,342389,0,0,0,0,0,0,0,0,0,0,14707,0,0,0,0,0,0,0,0,0,2418,2418,0,0,0,0,0,0,0,0,0,48,0,0,0,0,0,0,0,0,0,0,0,497,497,0,0,0,0,117782903,117782903,0,0,0,0,57,57,0,0,0,0,0,0,0,0,0,0,0,0,570,0,0,2739134,2739134,0,0,0,0,0,0,0,0,117692,117692,0,0,0,0,0,0,0,0,0,19387,19387,1155645,1155645,0,0,0,0,0,0,441,441,0,0,0,0,0,0,0,0,0,0,56,0,0,0,0,0,0,0,0,0,0]
private theorem audit2 : audited 2 mask2 data2 := by decide +kernel
private theorem amount2 : 11+inside 2≤23 := by decide +kernel

private def groups2_0 : C13ChordCover.Certificate Cell := (.cover [[0],[66],[60,49,18],[24,64,44,3,43],[33,23,32],[6,17,48],[9,71,10],[22,31,63,42,2],[11,70,57],[58,59,69]])
private theorem check2_0 :
    C13ChordCover.checked (conflict mask2) (pool mask2 0) 11 groups2_0 = true := by decide +kernel
private theorem budget2_0 : budgeted 2 0 :=
  ⟨mask2,data2,11,groups2_0,audit2,check2_0,amount2⟩

private def groups2_1 : C13ChordCover.Certificate Cell := (.cover [[1],[67],[10,11],[61,50,19],[70,71,43,3],[49,18,7],[58,59,44,4],[24,65,25],[34,45],[36,32,64],[23,33]])
private theorem check2_1 :
    C13ChordCover.checked (conflict mask2) (pool mask2 1) 11 groups2_1 = true := by decide +kernel
private theorem budget2_1 : budgeted 2 1 :=
  ⟨mask2,data2,11,groups2_1,audit2,check2_1,amount2⟩

private def groups2_2 : C13ChordCover.Certificate Cell := (.cover [[2],[11],[68],[62,44,4],[71,20,51],[59,19,8],[50,5,36],[24,65,25],[33,37],[26,46,45,66],[34,35]])
private theorem check2_2 :
    C13ChordCover.checked (conflict mask2) (pool mask2 2) 11 groups2_2 = true := by decide +kernel
private theorem budget2_2 : budgeted 2 2 :=
  ⟨mask2,data2,11,groups2_2,audit2,check2_2,amount2⟩

private def groups2_3 : C13ChordCover.Certificate Cell := (.cover [[3],[60],[69],[0,27,67],[9,51,20],[12,52,63],[21,66,35],[47,6,34],[38,37],[36,25,5,26],[45,46]])
private theorem check2_3 :
    C13ChordCover.checked (conflict mask2) (pool mask2 3) 11 groups2_3 = true := by decide +kernel
private theorem budget2_3 : budgeted 2 3 :=
  ⟨mask2,data2,11,groups2_3,audit2,check2_3,amount2⟩

private def groups2_4 : C13ChordCover.Certificate Cell := (.cover [[4],[70],[61,60],[10,21,52],[1,0,28,68],[22,53,64],[13,12,27,67],[37,6,26],[46,47],[35,7,39],[38,48]])
private theorem check2_4 :
    C13ChordCover.checked (conflict mask2) (pool mask2 4) 11 groups2_4 = true := by decide +kernel
private theorem budget2_4 : budgeted 2 4 :=
  ⟨mask2,data2,11,groups2_4,audit2,check2_4,amount2⟩

private def groups2_5 : C13ChordCover.Certificate Cell := (.cover [[5],[71],[11,22,53],[47,7,27,68,28],[38,48,39],[65,54,23],[62,0,61],[12,13,8,40],[49,29,60],[2,1,69],[14]])
private theorem check2_5 :
    C13ChordCover.checked (conflict mask2) (pool mask2 5) 11 groups2_5 = true := by decide +kernel
private theorem budget2_5 : budgeted 2 5 :=
  ⟨mask2,data2,11,groups2_5,audit2,check2_5,amount2⟩
private theorem byFlag2 (i : Fin 6) : budgeted 2 i := by
  fin_cases i
  · exact budget2_0
  · exact budget2_1
  · exact budget2_2
  · exact budget2_3
  · exact budget2_4
  · exact budget2_5

private def mask3 : Nat := 5423343194721068367018318589308852032584821785778088283604306201114207482348446107136599567555702126574922932955588908287811586
private def data3 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,65,65,0,0,0,2739078,2739078,21913031,0,0,0,0,0,0,13379,13379,117636,941509,0,0,0,0,0,0,0,0,19331,144452,144452,0,0,0,0,0,0,0,385,385,3522,0,0,14038086,14038086,0,0,0,0,0,449,3970,3970,0,0,0,131478599,131478599,0,0,0,0,9,9,0,0,0,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0,0,0,0,0,1674,1674,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3594,31755,31755,0,16434830,16434830,0,0,0,0,0,0,0,667,667,256797,0,0,0,0,0,0,0,0,666,666,0,0,0,0,0,0,0,0,0,24,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,79397535,0,0,0,0,0,0,0,197276,0,0,0,0,0,0,0,0,0,0,0,230044,2032285,2032285,0,0,0,0,0,0,0,0,3427,5348,5348,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,225,0,0,0,0,0,0,0,0,0,0,0,32,0,0,0,0,0,0,0,0,0,0,0,0,3426,0,0,0,0,0,0,0,0,0,0,0,0,32099,32099,1840357,16258278,16258278,0,0,0,0,0,49,498,498,0,0,342390,0,0,0,0,0,0,0,0,0,0,342389,0,0,0,0,0,0,0,0,0,14707,0,0,0,0,0,0,0,0,0,0,2418,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,497,497,0,0,0,0,0,0,0,0,0,0,57,442,442,0,0,0,0,0,0,0,0,0,0,0,4539,4539,0,0,2739134,0,0,0,0,0,0,0,0,117692,117692,0,0,0,0,0,0,0,0,0,19387,19387,1155645,9245118,9245118,0,0,0,0,0,0,441,3130,0,0,0,0,0,0,0,0,0,56,0,0,0,0,0,0,0,0,0,0]
private theorem audit3 : audited 3 mask3 data3 := by decide +kernel
private theorem amount3 : 9+inside 3≤23 := by decide +kernel

private def groups3_0 : C13ChordCover.Certificate Cell := (.cover [[0],[66],[60,2,42,43],[48,6,17],[33,23,64,32],[70,69,11],[10,31,59],[44,58,71]])
private theorem check3_0 :
    C13ChordCover.checked (conflict mask3) (pool mask3 0) 9 groups3_0 = true := by decide +kernel
private theorem budget3_0 : budgeted 3 0 :=
  ⟨mask3,data3,9,groups3_0,audit3,check3_0,amount3⟩

private def groups3_1 : C13ChordCover.Certificate Cell := (.cover [[1],[67],[61,3,43,44],[71,70],[11,32],[24,65],[33,34],[7,49,18],[45,59]])
private theorem check3_1 :
    C13ChordCover.checked (conflict mask3) (pool mask3 1) 9 groups3_1 = true := by decide +kernel
private theorem budget3_1 : budgeted 3 1 :=
  ⟨mask3,data3,9,groups3_1,audit3,check3_1,amount3⟩

private def groups3_2 : C13ChordCover.Certificate Cell := (.cover [[2],[68],[62,44,45,4],[71,8,19],[50,36],[24,25,66],[33,34],[35,46]])
private theorem check3_2 :
    C13ChordCover.checked (conflict mask3) (pool mask3 2) 9 groups3_2 = true := by decide +kernel
private theorem budget3_2 : budgeted 3 2 :=
  ⟨mask3,data3,9,groups3_2,audit3,check3_2,amount3⟩

private def groups3_3 : C13ChordCover.Certificate Cell := (.cover [[3],[69],[9,20,51],[0,63],[12,26,67],[37,5],[25,45],[34,35],[46,47]])
private theorem check3_3 :
    C13ChordCover.checked (conflict mask3) (pool mask3 3) 9 groups3_3 = true := by decide +kernel
private theorem budget3_3 : budgeted 3 3 :=
  ⟨mask3,data3,9,groups3_3,audit3,check3_3,amount3⟩

private def groups3_4 : C13ChordCover.Certificate Cell := (.cover [[4],[70],[60,1],[0,13,68,27],[10,21,52],[35,46,6],[26,12],[38,48],[47,64]])
private theorem check3_4 :
    C13ChordCover.checked (conflict mask3) (pool mask3 4) 9 groups3_4 = true := by decide +kernel
private theorem budget3_4 : budgeted 3 4 :=
  ⟨mask3,data3,9,groups3_4,audit3,check3_4,amount3⟩

private def groups3_5 : C13ChordCover.Certificate Cell := (.cover [[5],[71],[11,22,53],[2,48,61],[7,47,65],[12,13,27],[0,28,39,49],[1,14,69],[60]])
private theorem check3_5 :
    C13ChordCover.checked (conflict mask3) (pool mask3 5) 9 groups3_5 = true := by decide +kernel
private theorem budget3_5 : budgeted 3 5 :=
  ⟨mask3,data3,9,groups3_5,audit3,check3_5,amount3⟩
private theorem byFlag3 (i : Fin 6) : budgeted 3 i := by
  fin_cases i
  · exact budget3_0
  · exact budget3_1
  · exact budget3_2
  · exact budget3_3
  · exact budget3_4
  · exact budget3_5

private def mask4 : Nat := 5419345872225449282345317811111208568462423436909687355461570052100735066483393951976696025966500901682254093008844667825971202
private def data4 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,65,65,0,0,0,0,0,0,0,0,0,0,0,0,13379,13379,0,7532102,7532102,0,0,0,0,0,0,0,0,144452,144452,1240645,0,0,0,0,0,0,0,0,28227,28227,0,14038086,14038086,0,0,0,0,0,0,3650,3650,0,0,0,131478599,131478599,0,0,0,0,9,9,0,0,0,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0,0,0,0,0,1674,0,0,941517,0,0,0,0,0,0,0,0,0,18059,18059,155084,0,0,0,0,0,0,0,0,0,0,0,1754765,1754765,0,0,0,0,0,0,457,457,0,0,0,16434830,0,0,0,0,0,0,0,0,667,667,0,518942,518942,0,0,0,0,0,0,666,666,0,518941,518941,0,0,0,0,0,0,24,0,0,0,0,0,0,0,0,0,0,0,281,281,0,0,0,0,9925278,0,0,0,0,0,0,0,27419,225948,0,0,0,0,0,0,0,0,0,0,29339,29339,256796,0,0,0,0,0,0,0,0,0,0,5348,5348,64869,0,0,0,0,0,0,0,0,5347,5347,64868,0,0,0,0,0,0,0,225,225,0,0,0,6880614,6880614,0,0,0,0,0,32,0,0,0,0,0,0,0,0,0,0,0,0,3426,3426,0,0,0,0,0,0,0,0,0,0,0,32099,234724,234724,0,0,0,0,0,0,0,0,0,1011,1011,0,342390,0,0,0,0,0,0,0,1010,0,0,342389,0,0,0,0,0,0,0,0,0,14707,14707,0,0,0,0,0,0,0,0,0,2418,0,0,1156085,1156085,0,0,0,0,0,0,48,0,0,0,0,0,0,0,0,0,0,0,497,497,0,0,0,15022454,15022454,0,0,0,0,0,0,122,122,0,0,0,2739135,2739135,0,0,0,0,121,121,0,0,0,2739134,2739134,0,0,0,0,0,0,0,13435,117692,117692,0,0,0,0,0,0,0,0,0,19387,19387,144508,0,0,0,0,0,0,0,441,441,0,0,0,0,0,0,0,0,0,0,56,0,0,0,0,0,0,0,0,0,0]
private theorem audit4 : audited 4 mask4 data4 := by decide +kernel
private theorem amount4 : 11+inside 4≤23 := by decide +kernel

private def groups4_0 : C13ChordCover.Certificate Cell := (.cover [[0],[66],[10,21,11],[61,29,60,50],[36,5,6],[49,18,7],[24,15,64,43],[22,32,23],[2,70,57],[69,59,58],[44,71]])
private theorem check4_0 :
    C13ChordCover.checked (conflict mask4) (pool mask4 0) 11 groups4_0 = true := by decide +kernel
private theorem budget4_0 : budgeted 4 0 :=
  ⟨mask4,data4,11,groups4_0,audit4,check4_0,amount4⟩

private def groups4_1 : C13ChordCover.Certificate Cell := (.cover [[1],[67],[11,22],[62,30,61,51],[23,33,44,65],[45,3,16],[71,70,8],[59,58,7],[60,19,50],[25,24],[6,36,37]])
private theorem check4_1 :
    C13ChordCover.checked (conflict mask4) (pool mask4 1) 11 groups4_1 = true := by decide +kernel
private theorem budget4_1 : budgeted 4 1 :=
  ⟨mask4,data4,11,groups4_1,audit4,check4_1,amount4⟩

private def groups4_2 : C13ChordCover.Certificate Cell := (.split 17 (.cover [[2],[68],[23,9],[20,61,62],[8,25,52]]) (.split 52 (.cover [[2],[68],[23,9],[26,36],[34,20],[59,4],[48,61]]) (.split 4 (.cover [[2],[63],[68],[23,9],[8,38,7],[20,26],[37,51]]) (.split 66 (.cover [[2],[23],[68],[71,31],[59,7],[24,63],[36,51],[61,62]]) (.split 51 (.cover [[2],[23],[34],[46],[63],[68],[48,38],[59,8],[71],[25,26]]) (.cover [[2],[68],[23,9],[46,45],[34,20,7],[59,8],[71,31],[61,48,62],[63,24],[38,25],[26,36,37]]))))))
private theorem check4_2 :
    C13ChordCover.checked (conflict mask4) (pool mask4 2) 11 groups4_2 = true := by decide +kernel
private theorem budget4_2 : budgeted 4 2 :=
  ⟨mask4,data4,11,groups4_2,audit4,check4_2,amount4⟩

private def groups4_3 : C13ChordCover.Certificate Cell := (.cover [[3],[69],[0,62,63,52],[10,27,67,21],[12,26,39,53],[9,8],[49,5,18],[35,46],[47],[25,36,64],[32,37,38]])
private theorem check4_3 :
    C13ChordCover.checked (conflict mask4) (pool mask4 3) 11 groups4_3 = true := by decide +kernel
private theorem budget4_3 : budgeted 4 3 :=
  ⟨mask4,data4,11,groups4_3,audit4,check4_3,amount4⟩

private def groups4_4 : C13ChordCover.Certificate Cell := (.cover [[4],[70],[1,0,28,68],[11,63,22,64,53],[10,9,27,40,54],[13,12],[47,33,6,19],[50,60],[39,26],[37,38,65]])
private theorem check4_4 :
    C13ChordCover.checked (conflict mask4) (pool mask4 4) 11 groups4_4 = true := by decide +kernel
private theorem budget4_4 : budgeted 4 4 :=
  ⟨mask4,data4,11,groups4_4,audit4,check4_4,amount4⟩

private def groups4_5 : C13ChordCover.Certificate Cell := (.cover [[5],[71],[23,54,64,65],[24,7,38],[34,66,39,20],[2,29,1,12],[11,28,55,41,10],[48,61,14],[69,51],[0,13,27,40],[60]])
private theorem check4_5 :
    C13ChordCover.checked (conflict mask4) (pool mask4 5) 11 groups4_5 = true := by decide +kernel
private theorem budget4_5 : budgeted 4 5 :=
  ⟨mask4,data4,11,groups4_5,audit4,check4_5,amount4⟩
private theorem byFlag4 (i : Fin 6) : budgeted 4 i := by
  fin_cases i
  · exact budget4_0
  · exact budget4_1
  · exact budget4_2
  · exact budget4_3
  · exact budget4_4
  · exact budget4_5

private def mask5 : Nat := 5433909766579699540716484614286730504312011603191396473411429483441096845836528513210112192173857962337011029200820316016599042
private def data5 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,65,65,8067,8067,0,2739078,2739078,0,0,0,0,0,0,0,13379,13379,117636,7532102,7532102,0,0,0,0,0,0,0,19331,144452,144452,1240645,9248646,0,0,0,0,0,385,385,28227,28227,0,14038086,14038086,0,0,0,0,0,0,3650,3650,0,0,0,131478599,131478599,0,0,0,0,9,9,3531,3531,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,18059,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,457,0,0,0,0,16434830,0,0,0,0,0,0,0,0,667,667,225949,0,518942,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,29339,29339,2032285,2032285,14969630,0,0,0,0,0,0,0,3427,5348,5348,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,32099,234724,234724,16258278,16258278,0,0,0,0,0,49,49,1011,1011,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,497,0,0,0,0,15022454,0,0,0,0,0,0,0,442,442,0,0,0,2739135,0,0,0,0,0,121,121,4539,4539,0,0,0,0,0,0,0,0,0,0,13435,117692,117692,0,7528574,0,0,0,0,0,0,0,19387,19387,1237117,0,9245118,0,0,0,0,0,0,441,24699,24699,0,0,0,0,0,0,0,0,56,0,0,0,0,0,0,0,0,0,0]
private theorem audit5 : audited 5 mask5 data5 := by decide +kernel
private theorem amount5 : 9+inside 5≤23 := by decide +kernel

private def groups5_0 : C13ChordCover.Certificate Cell := (.cover [[0],[66],[10,11],[60,61],[71,32],[2,44,64],[5,6],[23,7,69,70],[59]])
private theorem check5_0 :
    C13ChordCover.checked (conflict mask5) (pool mask5 0) 9 groups5_0 = true := by decide +kernel
private theorem budget5_0 : budgeted 5 0 :=
  ⟨mask5,data5,9,groups5_0,audit5,check5_0,amount5⟩

private def groups5_1 : C13ChordCover.Certificate Cell := (.cover [[1],[11],[67],[6,33],[62,45],[61,60,3],[65,7,8],[70,71]])
private theorem check5_1 :
    C13ChordCover.checked (conflict mask5) (pool mask5 1) 9 groups5_1 = true := by decide +kernel
private theorem budget5_1 : budgeted 5 1 :=
  ⟨mask5,data5,9,groups5_1,audit5,check5_1,amount5⟩

private def groups5_2 : C13ChordCover.Certificate Cell := (.cover [[2],[68],[71,8,9],[61,62,4],[24,7],[34,63],[36,66],[46]])
private theorem check5_2 :
    C13ChordCover.checked (conflict mask5) (pool mask5 2) 9 groups5_2 = true := by decide +kernel
private theorem budget5_2 : budgeted 5 2 :=
  ⟨mask5,data5,9,groups5_2,audit5,check5_2,amount5⟩

private def groups5_3 : C13ChordCover.Certificate Cell := (.cover [[3],[69],[0,62,63],[10,9,67],[25,5],[35,8],[37,64],[47]])
private theorem check5_3 :
    C13ChordCover.checked (conflict mask5) (pool mask5 3) 9 groups5_3 = true := by decide +kernel
private theorem budget5_3 : budgeted 5 3 :=
  ⟨mask5,data5,9,groups5_3,audit5,check5_3,amount5⟩

private def groups5_4 : C13ChordCover.Certificate Cell := (.cover [[4],[60],[70],[0,1,63],[9,10],[11,64],[65,26],[6,38,68]])
private theorem check5_4 :
    C13ChordCover.checked (conflict mask5) (pool mask5 4) 9 groups5_4 = true := by decide +kernel
private theorem budget5_4 : budgeted 5 4 :=
  ⟨mask5,data5,9,groups5_4,audit5,check5_4,amount5⟩

private def groups5_5 : C13ChordCover.Certificate Cell := (.cover [[5],[71],[0,1],[10,11],[61,60],[65,64,2],[69,7,27],[12,39,66],[48]])
private theorem check5_5 :
    C13ChordCover.checked (conflict mask5) (pool mask5 5) 9 groups5_5 = true := by decide +kernel
private theorem budget5_5 : budgeted 5 5 :=
  ⟨mask5,data5,9,groups5_5,audit5,check5_5,amount5⟩
private theorem byFlag5 (i : Fin 6) : budgeted 5 i := by
  fin_cases i
  · exact budget5_0
  · exact budget5_1
  · exact budget5_2
  · exact budget5_3
  · exact budget5_4
  · exact budget5_5

private def mask6 : Nat := 5416701648349075317371150784417543506156253298154377813486787289322565176990870383914695176094281345245330937087592131376766978
private def data6 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,65,65,962,0,0,0,21913031,21913031,0,0,0,0,0,0,13379,13379,941509,7532102,7532102,0,0,0,0,0,0,0,0,144452,144452,1240645,0,0,0,0,0,0,0,3522,28227,28227,0,14038086,14038086,112305095,0,0,0,0,449,3650,3650,0,0,0,131478599,131478599,0,0,0,0,9,9,458,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1674,0,0,0,0,0,0,0,0,0,0,0,0,18059,0,0,0,0,0,0,0,0,0,0,0,0,0,1754765,0,0,0,0,0,0,0,457,3594,0,0,0,16434830,0,0,0,0,0,0,0,0,667,667,29340,256797,518942,0,0,0,0,0,0,666,0,0,0,0,0,0,0,0,0,0,24,0,0,0,0,0,0,0,0,0,0,0,281,0,0,0,0,0,0,79397535,0,0,0,0,0,0,27419,0,0,0,0,0,0,0,0,0,0,0,29339,230044,230044,0,0,0,0,0,0,0,0,0,0,5348,5348,0,0,0,0,0,0,0,0,0,5347,0,0,0,0,0,0,0,0,0,225,0,0,0,0,0,0,0,0,0,0,0,32,0,0,0,0,0,0,0,0,0,0,0,0,3426,3426,0,0,0,0,0,0,0,0,0,0,0,32099,234724,1840357,1840357,0,0,0,0,0,0,0,498,498,1011,0,0,342390,0,0,0,0,0,0,0,0,0,342389,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2418,2418,0,0,0,0,0,0,0,0,0,48,0,0,0,0,0,0,0,0,0,0,0,497,0,0,0,0,15022454,117782903,0,0,0,0,0,57,57,122,0,0,0,0,0,0,0,0,0,0,0,570,0,0,2739134,0,0,0,0,0,0,0,0,13435,117692,117692,0,0,0,0,0,0,0,0,0,19387,19387,1155645,0,0,0,0,0,0,0,441,0,0,0,0,0,0,0,0,0,0,0,56,0,0,0,0,0,0,0,0,0,0]
private theorem audit6 : audited 6 mask6 data6 := by decide +kernel
private theorem amount6 : 9+inside 6≤23 := by decide +kernel

private def groups6_0 : C13ChordCover.Certificate Cell := (.cover [[0],[66],[18,49,60],[10,11,69],[6,24,64],[44,58,59],[22,32,43,71],[2,57,70],[23]])
private theorem check6_0 :
    C13ChordCover.checked (conflict mask6) (pool mask6 0) 9 groups6_0 = true := by decide +kernel
private theorem budget6_0 : budgeted 6 0 :=
  ⟨mask6,data6,9,groups6_0,audit6,check6_0,amount6⟩

private def groups6_1 : C13ChordCover.Certificate Cell := (.cover [[1],[67],[11,70],[36,50],[19,61],[3,44,58,71],[23,33,65],[7,24,25],[45,59]])
private theorem check6_1 :
    C13ChordCover.checked (conflict mask6) (pool mask6 1) 9 groups6_1 = true := by decide +kernel
private theorem budget6_1 : budgeted 6 1 :=
  ⟨mask6,data6,9,groups6_1,audit6,check6_1,amount6⟩

private def groups6_2 : C13ChordCover.Certificate Cell := (.cover [[2],[68],[62,20,51],[71,8],[59,45,4],[34,66],[46,26],[24,25],[36,37]])
private theorem check6_2 :
    C13ChordCover.checked (conflict mask6) (pool mask6 2) 9 groups6_2 = true := by decide +kernel
private theorem budget6_2 : budgeted 6 2 :=
  ⟨mask6,data6,9,groups6_2,audit6,check6_2,amount6⟩

private def groups6_3 : C13ChordCover.Certificate Cell := (.cover [[3],[69],[9,26,27,67],[0,63,52],[21,35],[38,25],[36,37,5],[46,47]])
private theorem check6_3 :
    C13ChordCover.checked (conflict mask6) (pool mask6 3) 9 groups6_3 = true := by decide +kernel
private theorem budget6_3 : budgeted 6 3 :=
  ⟨mask6,data6,9,groups6_3,audit6,check6_3,amount6⟩

private def groups6_4 : C13ChordCover.Certificate Cell := (.cover [[4],[70],[10,28,68,27],[0,1],[60,39],[12,26,53],[22,64],[47,6],[37,38]])
private theorem check6_4 :
    C13ChordCover.checked (conflict mask6) (pool mask6 4) 9 groups6_4 = true := by decide +kernel
private theorem budget6_4 : budgeted 6 4 :=
  ⟨mask6,data6,9,groups6_4,audit6,check6_4,amount6⟩

private def groups6_5 : C13ChordCover.Certificate Cell := (.cover [[5],[71],[11,69,29,28],[23,65,54],[1,2,12],[0,40,13,27],[61,60],[7,38,39,48]])
private theorem check6_5 :
    C13ChordCover.checked (conflict mask6) (pool mask6 5) 9 groups6_5 = true := by decide +kernel
private theorem budget6_5 : budgeted 6 5 :=
  ⟨mask6,data6,9,groups6_5,audit6,check6_5,amount6⟩
private theorem byFlag6 (i : Fin 6) : budgeted 6 i := by
  fin_cases i
  · exact budget6_0
  · exact budget6_1
  · exact budget6_2
  · exact budget6_3
  · exact budget6_4
  · exact budget6_5

private def mask7 : Nat := 5452398670663306238732479255731570305912723860120251148050963138474968470287972887747310889506225294791697652266926047202500610
private def data7 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,65,65,8067,8067,0,2739078,2739078,21913031,0,0,0,0,0,1090,1090,73604,641925,641925,41086535,41086535,0,0,0,0,0,0,19331,144452,144452,1240645,9248646,0,0,0,0,0,0,2946,2946,192068,1455173,1455173,93134727,93134727,0,0,0,0,449,3650,3650,0,0,0,131478599,131478599,0,0,0,0,9,9,3531,3531,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,457,0,0,0,0,16434830,0,0,0,0,0,0,0,82,82,28244,28244,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,254036,2054357,119757015,0,0,0,0,0,0,0,3427,5348,5348,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,32099,234724,1840357,16258278,16258278,0,0,0,0,0,0,426,4011,4011,42797,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1877805,14722862,130066223,0,0,0,0,0,57,442,442,0,0,0,0,0,0,0,0,0,121,0,4539,4539,0,0,0,0,0,0,0,0,0,0,8763,70076,641981,0,0,0,0,0,0,0,0,0,19387,19387,1155645,0,0,0,0,0,0,0,0,0,3002,23611,188540,0,0,0,0,0,0,0,56,0,0,0,0,0,0,0,0,0,0]
private theorem audit7 : audited 7 mask7 data7 := by decide +kernel
private theorem amount7 : 8+inside 7≤23 := by decide +kernel

private def groups7_0 : C13ChordCover.Certificate Cell := (.cover [[0],[66],[60,2],[6,64],[44,71],[10,69,11],[23,70]])
private theorem check7_0 :
    C13ChordCover.checked (conflict mask7) (pool mask7 0) 8 groups7_0 = true := by decide +kernel
private theorem budget7_0 : budgeted 7 0 :=
  ⟨mask7,data7,8,groups7_0,audit7,check7_0,amount7⟩

private def groups7_1 : C13ChordCover.Certificate Cell := (.cover [[1],[67],[11,70],[7,65],[45,3],[61],[71]])
private theorem check7_1 :
    C13ChordCover.checked (conflict mask7) (pool mask7 1) 8 groups7_1 = true := by decide +kernel
private theorem budget7_1 : budgeted 7 1 :=
  ⟨mask7,data7,8,groups7_1,audit7,check7_1,amount7⟩

private def groups7_2 : C13ChordCover.Certificate Cell := (.cover [[2],[68],[62,4],[36,66],[46],[8,71]])
private theorem check7_2 :
    C13ChordCover.checked (conflict mask7) (pool mask7 2) 8 groups7_2 = true := by decide +kernel
private theorem budget7_2 : budgeted 7 2 :=
  ⟨mask7,data7,8,groups7_2,audit7,check7_2,amount7⟩

private def groups7_3 : C13ChordCover.Certificate Cell := (.cover [[3],[69],[9,67],[0,63],[37,5],[47]])
private theorem check7_3 :
    C13ChordCover.checked (conflict mask7) (pool mask7 3) 8 groups7_3 = true := by decide +kernel
private theorem budget7_3 : budgeted 7 3 :=
  ⟨mask7,data7,8,groups7_3,audit7,check7_3,amount7⟩

private def groups7_4 : C13ChordCover.Certificate Cell := (.cover [[4],[70],[10,68],[0,1],[60],[38,6],[64]])
private theorem check7_4 :
    C13ChordCover.checked (conflict mask7) (pool mask7 4) 8 groups7_4 = true := by decide +kernel
private theorem budget7_4 : budgeted 7 4 :=
  ⟨mask7,data7,8,groups7_4,audit7,check7_4,amount7⟩

private def groups7_5 : C13ChordCover.Certificate Cell := (.cover [[5],[71],[11,69],[65,7],[0,39],[1,2,12],[60,61]])
private theorem check7_5 :
    C13ChordCover.checked (conflict mask7) (pool mask7 5) 8 groups7_5 = true := by decide +kernel
private theorem budget7_5 : budgeted 7 5 :=
  ⟨mask7,data7,8,groups7_5,audit7,check7_5,amount7⟩
private theorem byFlag7 (i : Fin 6) : budgeted 7 i := by
  fin_cases i
  · exact budget7_0
  · exact budget7_1
  · exact budget7_2
  · exact budget7_3
  · exact budget7_4
  · exact budget7_5
theorem checked (f : Fin 8) (i : Fin 6) : budgeted f i := by
  fin_cases f
  · exact byFlag0 i
  · exact byFlag1 i
  · exact byFlag2 i
  · exact byFlag3 i
  · exact byFlag4 i
  · exact byFlag5 i
  · exact byFlag6 i
  · exact byFlag7 i
#print axioms checked
end Erdos556External.C14Seven
