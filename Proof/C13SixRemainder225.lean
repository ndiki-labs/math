module
import Mathlib.Data.Finset.Basic
import all C13SixNearCutBudget

/-! Christian Hissibini, private. A remainder with 225 edges
and the certified caps after one and two deletions is bipartite. -/
namespace Erdos556External.C13SixRemainder225

open RamseyC12 C12CliqueExteriorPaths C13PathsOnDisjointSets
open C13CliqueTenRowLedger (row directed_rows)
open C13PartitionEdgeLedger (directed diagonal symmetric)
open C12ShortCircumference (relation)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

def Quiet {n : Nat} (G : Graph n) (A : Finset (Fin n)) : Prop :=
  ∀ x∈A,∀ y∈A,G.adj x y≠true

private theorem rowErase {n : Nat} (G : Graph n) (W : Finset (Fin n)) (v z : Fin n) :
    row G (W.erase z) v=(row G W v).erase z := by
  ext x
  simp only [row,Finset.mem_filter,Finset.mem_erase]
  tauto

private theorem delete {n : Nat} (G : Graph n) (W : Finset (Fin n)) {z : Fin n} (hz : z∈W) :
    G.edgeCountIn W.toList=G.edgeCountIn (W.erase z).toList+(row G W z).card := by
  classical
  have dis : Disjoint ({z}:Finset (Fin n)) (W.erase z) := by simp
  have edges := (nearBipSplit%) G {z} (W.erase z) dis
  rw [Finset.singleton_union,Finset.insert_erase hz,directed_rows,Finset.sum_singleton,
    show G.edgeCountIn ({z} : Finset (Fin n)).toList=0 by simp [Graph.edgeCountIn,Graph.degreeIn],
    Nat.zero_add,rowErase] at edges
  have noLoop : z∉row G W z := by
    intro mem
    have edge := (Finset.mem_filter.mp mem).2
    simp [G.loopless] at edge
  rw [Finset.erase_eq_of_notMem noLoop] at edges
  exact edges

private theorem quiet_iff_zero {n : Nat} (G : Graph n) (A : Finset (Fin n)) :
    Quiet G A ↔ G.edgeCountIn A.toList=0 := by
  classical
  have eq := diagonal G A
  rw [directed_rows] at eq
  constructor
  · intro quiet
    have zero (x : Fin n) (hx : x∈A) : (row G A x).card=0 := by
      rw [Finset.card_eq_zero,Finset.eq_empty_iff_forall_notMem]
      exact fun y hy=>quiet x hx y (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hy).2
    rw [Finset.sum_eq_zero zero] at eq
    omega
  intro zero x hx y hy edge
  have pos : 0<(row G A x).card := Finset.card_pos.mpr ⟨y,Finset.mem_filter.mpr ⟨hy,edge⟩⟩
  have fit := Finset.single_le_sum (f:=fun z=>(row G A z).card) (fun _ _=>Nat.zero_le _) hx
  omega

private theorem row_split {n : Nat} (G : Graph n) {A B W : Finset (Fin n)}
    (apart : Disjoint A B) (cover : A∪B=W) (x : Fin n) :
    (row G W x).card=(row G A x).card+(row G B x).card := by
  have dis : Disjoint (row G A x) (row G B x) :=
    apart.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have union : row G A x∪row G B x=row G W x := by
    rw [←cover]
    ext y
    simp only [row,Finset.mem_union,Finset.mem_filter]
    tauto
  rw [←union,Finset.card_union_of_disjoint dis]

private theorem joins_high {n : Nat} (G : Graph n) {A B : Finset (Fin n)} (apart : Disjoint A B)
    (countA : 6≤A.card) (countB : B.card≤16)
    (rowA : ∀ x∈A,(row G B x).card=14)
    {x y u v : Fin n} (hx : x∈B) (hy : y∈B) (xy : x≠y)
    (hu : u∈row G A x) (hv : v∈row G A y) (uv : u≠v)
    (edge : G.adj x y=true) : G.ContainsCycle 13 := by
  classical
  let D := (B.erase x).erase y
  have dis : Disjoint A D := apart.mono_right ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
  have overlap (a : Fin n) (ha : a∈A) (b : Fin n) (hb : b∈A) (_ : a≠b) :
      5≤(row G D a∩row G D b).card := by
    have first := rowA a ha
    have second := rowA b hb
    have cap := Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      : row G D a∪row G D b⊆D)
    have dCap : D.card≤B.card := Finset.card_le_card ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
    have erow (z : Fin n) : (row G B z).card≤(row G D z).card+2 := by
      unfold D
      rw [rowErase,rowErase]
      have loss (T : Finset (Fin n)) (x : Fin n) : T.card≤(T.erase x).card+1 := by
        by_cases hx : x∈T
        · exact (Finset.card_erase_add_one hx).ge
        rw [Finset.erase_eq_of_notMem hx]
        omega
      have pay := loss (row G B z) x
      have pay' := loss ((row G B z).erase x) y
      omega
    have counts := Finset.card_union_add_card_inter (row G D a) (row G D b)
    have aDel := erow a
    have bDel := erow b
    omega
  obtain ⟨P⟩ := C13SixDenseCutPaths.even_path G A D dis (r:=5) (by decide) countA overlap
    (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hv).1 uv
  have xA : x∉A := fun h=>Finset.disjoint_left.mp apart h hx
  have yA : y∉A := fun h=>Finset.disjoint_left.mp apart h hy
  have xOut : x∉A∪D := by simp [xA,D]
  have yOut : y∉A∪D := by simp [yA,D]
  have left : Disjoint ({x}:Set (Fin n)) (↑(A∪D):Set (Fin n)) :=
    Set.disjoint_left.mpr (by simpa using xOut)
  have right : Disjoint (({x}:Set (Fin n))∪↑(A∪D)) ({y}:Set (Fin n)) := by
    apply Set.disjoint_left.mpr
    intro z hz eq
    rw [Set.mem_singleton_iff] at eq
    subst z
    exact hz.elim (fun h=>xy (Set.mem_singleton_iff.mp h).symm) yOut
  let Q := connect (cutSolo% G x) P left (Finset.mem_filter.mp hu).2
  let R := connect Q (cutSolo% G y) right ((G.symm _ _).trans (Finset.mem_filter.mp hv).2)
  exact closes G R ((G.symm _ _).trans edge)

theorem forbidden {n : Nat} (G : Graph n) (W : Finset (Fin n)) (size : W.card=31)
    (avoid : ¬G.ContainsCycle 13) (amount : G.edgeCountIn W.toList=225)
    (cap30 : ∀ S⊆W,S.card=30→G.edgeCountIn S.toList≤211)
    (cap29 : ∀ S⊆W,S.card=29→G.edgeCountIn S.toList≤197)
    (noBip : ∀ A B : Finset (Fin n),Disjoint A B→A∪B=W→Quiet G A→Quiet G B→False) : False := by
  classical
  have degree (z : Fin n) (hz : z∈W) : 14≤(row G W z).card := by
    have count := Finset.card_erase_add_one hz
    have budget := cap30 (W.erase z) (Finset.erase_subset _ _) (by omega)
    have split := delete G W hz
    omega
  let A := W.filter (fun x=>(row G W x).card=14)
  let B := W\A
  have aW : A⊆W := Finset.filter_subset _ _
  have bW : B⊆W := Finset.sdiff_subset
  have apart : Disjoint A B := Finset.disjoint_left.mpr (fun _ ha hb=>(Finset.mem_sdiff.mp hb).2 ha)
  have cover : A∪B=W := Finset.union_sdiff_of_subset aW
  have sizes := Finset.card_union_of_disjoint apart
  rw [cover,size] at sizes
  have aDeg (x : Fin n) (hx : x∈A) : (row G W x).card=14 := (Finset.mem_filter.mp hx).2
  have bDeg (x : Fin n) (hx : x∈B) : 15≤(row G W x).card := by
    obtain ⟨inW,noA⟩ := Finset.mem_sdiff.mp hx
    have atLeast := degree x inW
    by_contra! lower
    exact noA (Finset.mem_filter.mpr ⟨inW,by omega⟩)
  have diag := diagonal G W
  rw [directed_rows,←cover,Finset.sum_union apart,cover,amount] at diag
  have countA := Finset.sum_congr rfl (fun x hx=>aDeg x hx)
  have countB := Finset.sum_le_sum (s:=B) bDeg
  rw [Finset.sum_const,Nat.nsmul_eq_mul] at countA countB
  have largeA : 15≤A.card := by omega
  have smallB : B.card≤16 := by omega
  have quietA : Quiet G A := by
    intro x hx y hy edge
    have ne : x≠y := by rintro rfl;simp [G.loopless] at edge
    have yStill : y∈W.erase x := Finset.mem_erase.mpr ⟨ne.symm,aW hy⟩
    have del1 := delete G W (aW hx)
    have del2 := delete G (W.erase x) yStill
    have two : ((W.erase x).erase y).card=29 := by
      have one := Finset.card_erase_add_one (aW hx)
      have two := Finset.card_erase_add_one yStill
      omega
    have budget := cap29 ((W.erase x).erase y)
      ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)) two
    have onRow : x∈row G W y := Finset.mem_filter.mpr ⟨aW hx,(G.symm _ _).trans edge⟩
    rw [rowErase] at del2
    have loss := Finset.card_erase_add_one onRow
    have dx := aDeg x hx
    have dy := aDeg y hy
    omega
  have rowA (x : Fin n) (hx : x∈A) : (row G B x).card=14 := by
    have empty : row G A x=∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun y hy=>
      quietA x hx y (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hy).2)
    have split := row_split G apart cover x
    rw [empty,Finset.card_empty,aDeg x hx,Nat.zero_add] at split
    exact split.symm
  have inB : G.edgeCountIn B.toList≤15 := by
    have bill := (nearBipSplit%) G A B apart
    rw [cover,amount,(quiet_iff_zero G A).mp quietA,Nat.zero_add,
      directed_rows,Finset.sum_congr rfl rowA,Finset.sum_const,Nat.nsmul_eq_mul] at bill
    omega
  by_cases quietB : Quiet G B
  · exact noBip A B apart cover quietA quietB
  unfold Quiet at quietB
  push Not at quietB
  obtain ⟨x,hx,y,hy,edge⟩ := quietB
  have adj : G.adj x y=true := by simpa using edge
  have ne : x≠y := by rintro rfl;simp [G.loopless] at adj
  have zero : (row G A x).card=0 ∨ (row G A y).card=0 := by
    by_contra! noZero
    obtain ⟨u,hu⟩ := Finset.card_pos.mp (show 0<(row G A x).card by omega)
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0<(row G A y).card by omega)
    have same {u v : Fin n} (hu : u∈row G A x) (hv : v∈row G A y) : u=v := by
      by_contra uv
      exact avoid (joins_high G apart (by omega) smallB rowA hx hy ne hu hv uv adj)
    have oneX : (row G A x).card≤1 := Finset.card_le_one.mpr (fun a ha b hb=>
      (same ha hv).trans (same hb hv).symm)
    have oneY : (row G A y).card≤1 := Finset.card_le_one.mpr (fun a ha b hb=>
      (same hu ha).symm.trans (same hu hb))
    have splitX := row_split G apart cover x
    have splitY := row_split G apart cover y
    have highX := bDeg x hx
    have highY := bDeg y hy
    have delX := delete G B hx
    have delY := delete G (B.erase x) (Finset.mem_erase.mpr ⟨ne.symm,hy⟩)
    rw [rowErase] at delY
    have xRow : x∈row G B y := Finset.mem_filter.mpr ⟨hx,(G.symm _ _).trans adj⟩
    have rowLoss := Finset.card_erase_add_one xRow
    omega
  obtain ⟨z,hz,empty⟩ : ∃ z∈B,(row G A z).card=0 := zero.elim
    (fun h=>⟨x,hx,h⟩) (fun h=>⟨y,hy,h⟩)
  have sortZ := bDeg z hz
  have splitZ := row_split G apart cover z
  have delZ := delete G B hz
  have restQuiet : Quiet G (B.erase z) :=
    (quiet_iff_zero G _).mpr (by omega)
  have zA : z∉A := fun h=>Finset.disjoint_left.mp apart h hz
  have sideQuiet : Quiet G (insert z A) := by
    intro u hu v hv edge
    have zeroSet := Finset.card_eq_zero.mp empty
    rcases Finset.mem_insert.mp hu with hu|uA
    · subst u
      rcases Finset.mem_insert.mp hv with hv|vA
      · subst v
        simp [G.loopless] at edge
      have bad : v∈row G A z := Finset.mem_filter.mpr ⟨vA,edge⟩
      simpa [zeroSet] using bad
    rcases Finset.mem_insert.mp hv with hv|vA
    · subst v
      have bad : u∈row G A z := Finset.mem_filter.mpr ⟨uA,(G.symm _ _).trans edge⟩
      simpa [zeroSet] using bad
    exact quietA u uA v vA edge
  have sep : Disjoint (insert z A) (B.erase z) := Finset.disjoint_left.mpr (by
    intro w hm hn
    rcases Finset.mem_insert.mp hm with rfl|hA
    · exact (Finset.notMem_erase _ _) hn
    exact Finset.disjoint_left.mp apart hA (Finset.mem_of_mem_erase hn))
  have union : insert z A∪B.erase z=W := by
    rw [Finset.insert_union,←Finset.union_insert,Finset.insert_erase hz,cover]
  exact noBip _ _ sep union sideQuiet restQuiet

#print axioms forbidden
end Erdos556External.C13SixRemainder225

