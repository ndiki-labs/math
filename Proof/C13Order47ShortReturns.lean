module
import all C13Order47ShortProfiles
import all C13Order45Dense29

/-! Christian Hissibini, private. Close the twelve-edge return of a
five-clique and the thirteen-edge return of a four-clique at order 47. -/
namespace Erdos556External.C13Order47ShortReturns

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
open C13Order43MotifEmbedding (ModeOf)
open C13Order43MotifPaid (support contactCount)
open C12ShortCircumference (relation)
open C13Order47ShortProfiles (tag len q maxCore anchors chords address base reached Fits core)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

private def shape (s : Fin 2) : Fin 6 := if s=0 then 4 else 3

private theorem case_of_chord {n : Nat} {G : Graph n} (T : Triangular G)
    (s : Fin 2) (kind : T.a=tag s) (length : T.route.length=len s)
    (width : (exterior T).card=29) (avoid : ¬G.ContainsCycle 13)
    (dense : 389≤G.edgeCount) (C : Option (Chord T)) {b : Option (Nat × Nat)}
    (identified : C.map (fun c=>(c.a.val,c.b.val))=b)
    (chord : Nat) (pathCap : G.edgeCountIn (pathSet T).toList≤T.route.length+chord)
    (fits : Fits s (core s chord (anchors s b)) (base s b) (reached s b)) : False := by
  classical
  let v : ModeOf T (shape s) :=
    ⟨((by decide : ∀ s : Fin 2,C13Order43MotifModel.len (shape s)=len s) s).trans length.symm,
      ((by decide : ∀ s : Fin 2,C13Order43MotifModel.clique (shape s)=clique (tag s)) s).trans
        (congrArg clique kind).symm⟩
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
  have topMark (z : Fin n) (hz : z∈marked T) : f z≤6 := by
    have top := C13Order43MotifPaid.row_le v (Finset.mem_filter.mp hz).1 avoid
    exact top.trans_eq ((by decide +kernel : ∀ s : Fin 2,C13Order43MotifModel.cap (shape s)=6) s)
  have noSixLight : (C13Order45MotifLight.candidates (shape s) 6).isEmpty=true :=
    (by decide +kernel : ∀ s : Fin 2,(C13Order45MotifLight.candidates (shape s) 6).isEmpty=true) s
  have topLight (z : Fin n) (hz : z∈light T) : f z≤5 :=
    C13Order45MotifLight.cap v hz avoid noSixLight
  have separated {x y : Fin n} (xL : x∈light T) (yL : y∈light T) (dx : 5≤f x) (dy : 5≤f y)
      (i : Fin 2) (P : On (relation G) (i.val+1) x y (↑(exterior T) : Set (Fin n))) : False :=
    C13Order45MotifLight.forbidden v ((by decide : ∀ s : Fin 2,shape s=3 ∨ shape s=4) s) avoid i xL yL dx dy P
  have crosses : directed G (pathSet T) (cliqueSet T.vertices)≤anchors s b := by
    have H := C13ShortReturnAnchorBudget.paid T C
    have equal : C13ShortReturnAnchorBudget.charge (clique T.a) (threshold T.a) T.route.length
        (C.map (fun c=>(c.a.val,c.b.val)))=anchors s b := by
      rw [identified,length,congrArg clique kind,congrArg threshold kind]
      rfl
    exact H.trans_eq equal
  by_cases large : 198≤G.edgeCountIn (exterior T).toList
  · have noSix :=
      (priorTuran% C13Order46ShortLightProfiles Erdos556External.C13Order46ShortLightProfiles.noSix) T
    obtain ⟨D⟩ := (priorTuran% C13Order45Dense29 Erdos556External.C13Order45Dense29.recruit)
      G _ width avoid noSix large
    have paid := C13Order46ShortClean.paid D avoid f 6 (by decide) topMark topLight
      (fun xL yL dx dy P=>separated xL yL dx dy 1 P)
    have fee := C13Order47ShortProfiles.fee_le s fits
    have feeBound : maxCore s≤46 := (by decide : ∀ s : Fin 2,maxCore s≤46) s
    have ledger := C13Order47ShortBudget.ledger T pathCap crosses f fEq
    have sizes := Finset.card_union_of_disjoint D.apart
    rw [D.cover,width] at sizes
    have productTable : ∀ i : Fin 30,i.val*(29-i.val)≤210 := by decide +kernel
    have product := productTable ⟨D.A.card,by omega⟩
    change D.A.card*(29-D.A.card)≤210 at product
    rw [show 29-D.A.card=D.B.card by omega] at product
    have eFit := D.product
    have defects := C13Order44CleanFee.dirtyCap D
    change _≤2*((D.A.card*D.B.card-G.edgeCountIn (exterior T).toList)/2) at defects
    have boundCore : (RamseyC9.edgePairs (clique T.a)).length+T.route.length+chord+anchors s b≤46 := by
      rw [length,kind]
      exact fee.trans feeBound
    rw [width] at paid
    change (∑ z∈exterior T,f z)≤4*29+2*((exterior T)\C13Order44CleanFee.clean D).card+4 at paid
    omega
  have widthFit : 29≤34 := by decide
  have brief : T.route.length≤22 := length.trans_le ((by decide : ∀ s : Fin 2,len s≤22) s)
  have room : 2*(degree T.a-1)≤29 := by
    rw [kind]
    exact (by decide : ∀ s : Fin 2,2*(degree (tag s)-1)≤29) s
  have qPos : 1≤q s := (by decide : ∀ s : Fin 2,1≤q s) s
  have markedCap (free : C13SmallCliqueMarkedPathBound.Free G (marked T) (threshold T.a)) :
      G.edgeCountIn (marked T).toList≤(threshold T.a-1)*(marked T).card/2-0 := by
    have first := (by decide : ∀ a : Fin 3,1≤threshold a) T.a
    have paid := C13SmallCliqueMarkedPathBound.paid G (marked T) first free
    omega
  apply C13Order47ShortBudget.sparse T C (lightMin:=5) width widthFit brief room qPos pathCap crosses avoid dense
    (by omega : G.edgeCountIn (exterior T).toList≤197) f fEq markedCap topMark topLight
    (fun xL yL dx dy i P=>separated xL yL dx dy i P)
  dsimp only
  rw [identified,length,kind]
  exact C13Order47ShortProfiles.strict s fits

theorem excludes {n : Nat} {G : Graph n} (T : Triangular G) (s : Fin 2)
    (kind : T.a=tag s) (length : T.route.length=len s)
    (width : (exterior T).card=29) (avoid : ¬G.ContainsCycle 13) (dense : 389≤G.edgeCount) :
    False := by
  rcases C13Order45MaxChord.recruit T with empty|hit
  · exact case_of_chord T s kind length width avoid dense none rfl 0
      (C13Order45MaxChord.straight T empty) (C13Order47ShortProfiles.straight s)
  obtain ⟨P⟩ := hit
  have room : P.code<64 := Finset.mem_range.mp (Finset.mem_filter.mp P.exists_edge).1
  have skip := C13Order45MaxChord.small P
  rw [kind] at skip
  let c : Fin 64 := ⟨P.code,room⟩
  have exact : (some (C13Order45MaxChord.actual P) : Option (Chord T)).map
      (fun c=>(c.a.val,c.b.val))=some (address s c.val) := by
    dsimp [address,c]
    rw [C13Order45MaxChord.actualLeft P,C13Order45MaxChord.actualRight P,length]
  have smallLen : len s-11<12 := (by decide : ∀ s : Fin 2,len s-11<12) s
  let row : Fin 12 := ⟨len s-11,smallLen⟩
  have lenEq : row.val+11=T.route.length := by
    have lo := (by decide : ∀ s : Fin 2,11≤len s) s
    change len s-11+11=T.route.length
    omega
  have a := C13SmallCliqueTightChords.paid T row lenEq
  have b := C13Order45MaxChord.paid P
  have b' := b.trans (Nat.add_le_add_left (List.toFinset_card_le _) _)
  have edges : G.edgeCountIn (pathSet T).toList≤T.route.length+chords s c.val := by
    have aa : C13SmallCliqueTightChords.cap T.a row=
        C13SmallCliqueTightChords.cap (tag s) row := congrArg (fun cl=>C13SmallCliqueTightChords.cap cl row) kind
    have bb : (C13Order45MaxChord.candidates (threshold T.a) T.route.length P.code).length=
        (C13Order45MaxChord.candidates (threshold (tag s)) (len s) c.val).length := by
      dsimp [c]
      rw [length,kind]
    rw [aa] at a
    rw [bb] at b'
    unfold chords
    rw [←Nat.add_min_add_left]
    exact le_min a b'
  exact case_of_chord T s kind length width avoid dense
    (some (C13Order45MaxChord.actual P)) exact _ edges (C13Order47ShortProfiles.withChord s c skip)

#print axioms excludes
end Erdos556External.C13Order47ShortReturns
