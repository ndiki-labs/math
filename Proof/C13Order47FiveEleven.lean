module
import all C13Order47FiveElevenProfiles
import all C13Order47FiveElevenShore
import all C13Order47MarkedSevenCap
import all C13Order46ThreeContactBudget
import all C13Order46FiveEleven
import all C13Order45Dense30

/-! Christian Hissibini, private. Close the eleven-edge return of a five-clique at order 47. -/
namespace Erdos556External.C13Order47FiveEleven

open RamseyC12 C12CliqueExteriorPaths C13PathsOnDisjointSets
open C13ColourSmallCliqueReturns (Triangular)
open C13SmallCliquePhysicalCut (exterior marked light degree)
open C13SmallCliqueMarkedBlocks (clique threshold)
open C13SmallCliqueEarGeometry (slots)
open C13SmallCliqueChordCap (pathSet)
open C13CliqueNineShortBudget (cliqueSet)
open C13CliqueTenRowLedger (row)
open C13PartitionEdgeLedger (directed)
open C13Order45AnchorProfile (Chord)
open C13Order44CrownEmbedding (ModeOf)
open C13Order44CrownPaid (support contactCount)
open C12ShortCircumference (relation)
open C13Order47FiveElevenProfiles (anchors chords address base reached Fits)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

private theorem case_of_chord {n : Nat} {G : Graph n} (T : Triangular G)
    (kind : T.a=2) (length : T.route.length=11)
    (width : (exterior T).card=30) (avoid : ¬G.ContainsCycle 13)
    (dense : 389≤G.edgeCount) (C : Option (Chord T)) {b : Option (Nat × Nat)}
    (identified : C.map (fun c=>(c.a.val,c.b.val))=b)
    (chord : Nat) (pathCap : G.edgeCountIn (pathSet T).toList≤T.route.length+chord)
    (fits : Fits (21+chord+anchors b) (base b) (reached b)) : False := by
  classical
  let v : ModeOf T 0 := ⟨length.symm,by rw [kind];decide⟩
  let f (z : Fin n) := (support v z).length
  have fEq (z : Fin n) : f z=(attachments G T.vertices z).card+(slots T.route z).card := by
    have dis : Disjoint (cliqueSet T.vertices) (pathSet T) := Finset.disjoint_left.mpr (by
      intro x hx hp
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hp
      exact T.route.route.exterior i ((C13CliqueNineShortBudget.in_clique T.vertices _).mp hx))
    have split : Disjoint (row G (cliqueSet T.vertices) z) (row G (pathSet T) z) :=
      dis.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have rowUnion : row G (cliqueSet T.vertices∪pathSet T) z=
        row G (cliqueSet T.vertices) z∪row G (pathSet T) z := by
      unfold row
      rw [Finset.filter_union]
    change (support v z).length=_
    rw [contactCount,rowUnion,Finset.card_union_of_disjoint split,
      (priorTuran% C13SmallCliqueBudget Erdos556External.C13SmallCliqueBudget.slotCount),
      (priorTuran% C13SmallCliqueBudget Erdos556External.C13SmallCliqueBudget.anchorCount)]
  have topAll (z : Fin n) (hz : z∈exterior T) : f z≤6 :=
    C13Order44CrownPaid.row_le v hz avoid
  have topMark (z : Fin n) (hz : z∈marked T) : f z≤6 :=
    topAll z (Finset.mem_filter.mp hz).1
  have noSixLight : (C13Order45CrownLight.candidates 0 6).isEmpty=true := by decide +kernel
  have topLight (z : Fin n) (hz : z∈light T) : f z≤5 :=
    C13Order45CrownLight.cap v hz avoid noSixLight
  have separated {x y : Fin n} (xL : x∈light T) (yL : y∈light T) (dx : 4≤f x) (dy : 4≤f y)
      (i : Fin 2) (P : On (relation G) (i.val+1) x y (↑(exterior T) : Set (Fin n))) : False :=
    (priorTuran% C13Order46FiveEleven Erdos556External.C13Order46FiveEleven.noPath)
      v xL yL avoid dx dy i P
  have crosses : directed G (pathSet T) (cliqueSet T.vertices)≤anchors b := by
    have H := C13ShortReturnAnchorBudget.paid T C
    have equal : C13ShortReturnAnchorBudget.charge (clique T.a) (threshold T.a) T.route.length
        (C.map (fun c=>(c.a.val,c.b.val)))=anchors b := by
      rw [identified,length,congrArg clique kind,congrArg threshold kind]
      rfl
    exact H.trans_eq equal
  by_cases large : 212≤G.edgeCountIn (exterior T).toList
  · have noSix :=
      (priorTuran% C13Order46ShortLightProfiles Erdos556External.C13Order46ShortLightProfiles.noSix) T
    obtain ⟨D⟩ := C13Order45Dense30.recruit G _ width avoid noSix large
    have paid := C13Order46ThreeContactBudget.paid D f topAll
      (fun hx hy ne dx dy=>C13Order47FiveElevenShore.incompatible v avoid D.apart
        D.cover.subset D.cleanA D.balanceB hx hy ne dx dy)
      (fun hx hy ne dx dy=>C13Order47FiveElevenShore.incompatible v avoid D.apart.symm
        (by rw [Finset.union_comm,D.cover]) D.cleanB D.balanceA hx hy ne dx dy)
    have fee := C13Order47FiveElevenProfiles.fee_le fits
    have ledger := C13Order47ShortBudget.ledger T pathCap crosses f fEq
    have sizes := Finset.card_union_of_disjoint D.apart
    rw [D.cover,width] at sizes
    have productTable : ∀ i : Fin 31,i.val*(30-i.val)≤225 := by decide +kernel
    have product := productTable ⟨D.A.card,by omega⟩
    change D.A.card*(30-D.A.card)≤225 at product
    rw [show 30-D.A.card=D.B.card by omega] at product
    have eFit := D.product
    have defects := C13Order44CleanFee.dirtyCap D
    change _≤2*((D.A.card*D.B.card-G.edgeCountIn (exterior T).toList)/2) at defects
    have corePaid : (RamseyC9.edgePairs (clique T.a)).length+T.route.length+chord+anchors b≤47 := by
      rw [length,congrArg clique kind]
      exact fee
    rw [width] at paid
    omega
  have brief : T.route.length≤22 := by omega
  have room : 2*(degree T.a-1)≤30 := by rw [kind];decide
  have markedCap (free : C13SmallCliqueMarkedPathBound.Free G (marked T) (threshold T.a)) :
      G.edgeCountIn (marked T).toList≤(threshold T.a-1)*(marked T).card/2-2 := by
    rw [show threshold T.a=7 by rw [kind];decide] at free ⊢
    have noSix := T.maximal
    rw [show clique T.a=5 by rw [kind];decide] at noSix
    have P := C13Order47MarkedSevenCap.paid G (marked T) free noSix
    omega
  apply C13Order47ShortBudget.sparse T C (lightMin:=4) width (by decide : 30≤34) brief room
    (by decide : 1≤6) pathCap crosses avoid dense (by omega : G.edgeCountIn (exterior T).toList≤211)
    f fEq markedCap topMark topLight
    (fun xL yL dx dy i P=>separated xL yL dx dy i P)
  dsimp only
  rw [identified,length,kind]
  exact C13Order47FiveElevenProfiles.strict fits

theorem excludes {n : Nat} {G : Graph n} (T : Triangular G)
    (kind : T.a=2) (length : T.route.length=11)
    (width : (exterior T).card=30) (avoid : ¬G.ContainsCycle 13) (dense : 389≤G.edgeCount) :
    False := by
  rcases C13Order45MaxChord.recruit T with empty|hit
  · exact case_of_chord T kind length width avoid dense none rfl 0
      (C13Order45MaxChord.straight T empty) (C13Order47FiveElevenProfiles.straight)
  obtain ⟨P⟩ := hit
  have room : P.code<64 := Finset.mem_range.mp (Finset.mem_filter.mp P.exists_edge).1
  have skip := C13Order45MaxChord.small P
  rw [show threshold T.a=7 by rw [kind];decide] at skip
  let c : Fin 64 := ⟨P.code,room⟩
  have exact : (some (C13Order45MaxChord.actual P) : Option (Chord T)).map
      (fun c=>(c.a.val,c.b.val))=some (address c.val) := by
    dsimp [address,c]
    rw [C13Order45MaxChord.actualLeft P,C13Order45MaxChord.actualRight P,length]
  let row : Fin 12 := 0
  have lenEq : row.val+11=T.route.length := length.symm
  have a := C13SmallCliqueTightChords.paid T row lenEq
  have b := C13Order45MaxChord.paid P
  have b' := b.trans (Nat.add_le_add_left (List.toFinset_card_le _) _)
  have edges : G.edgeCountIn (pathSet T).toList≤T.route.length+chords c.val := by
    have aa : C13SmallCliqueTightChords.cap T.a row=9 := by rw [kind];decide
    have bb : (C13Order45MaxChord.candidates (threshold T.a) T.route.length P.code).length=
        (C13Order45MaxChord.candidates 7 11 c.val).length := by
      dsimp [c]
      rw [length,kind]
      rfl
    rw [aa] at a
    rw [bb] at b'
    unfold chords
    rw [←Nat.add_min_add_left]
    exact le_min a b'
  exact case_of_chord T kind length width avoid dense
    (some (C13Order45MaxChord.actual P)) exact _ edges (C13Order47FiveElevenProfiles.withChord c skip)

#print axioms excludes
end Erdos556External.C13Order47FiveEleven
