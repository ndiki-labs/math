module
import all Erdos556External.OddNucleusAtStop188
namespace Erdos556External.OddSmallWitnessFrame

open Erdos556 BipartiteLayerTransport ActualBipartiteLayers
open CompleteCutPaths NucleusWitnessTypes ActualNucleusWitnessFrame
open SaturatedExterior ExteriorPartitionBudget
set_option autoImplicit false
set_option maxHeartbeats 3500000

/-! The return through a nucleus uses exact paths in the original cut only to
    recruit witnesses. Independent sides with an explicit reserve suffice. -/
private theorem build {m : Nat} (large : 12≤m)
    (colour : Erdos556.EdgeColouring (8*m+1)) (symmetric : ∀ x y,colour x y=colour y x)
    (red green blue : Fin 3) (rg : red≠green) (rb : red≠blue) (gb : green≠blue)
    (cycleFree : ¬MonochromaticCycle (2*m+1) colour)
    (sides : Bool→List (Fin (8*m+1))) (side : Bool)
    (layerDistinct : ∀ i,(sides i).Nodup)
    (layerApart : ∀ i,∀ x∈sides i,∀ y∈sides (!i),x≠y)
    (layerIndependent : ∀ i,∀ x∈sides i,∀ y∈sides i,x≠y→colour x y≠blue)
    (Z : List (Fin (8*m+1))) (zDistinct : Z.Nodup) (zStock : m+5≤Z.length)
    (zOutside : ∀ w∈Z,w∉pool sides)
    (zOneBlue : ∀ w∈Z,∀ a∈pool sides,∀ b∈pool sides,colour w a=blue→colour w b=blue→a=b)
    (nucleus : ActualTailJFromSparse.NucleusIn colour red green (sides side) m) :
    Nonempty (Data colour red green blue sides side m) := by
  classical
  have memberPool (s : Bool) (x : Fin (8*m+1)) (member : x∈sides s) : x∈pool sides := by
    cases s
    · exact List.mem_append_left _ member
    · exact List.mem_append_right _ member
  have simple : Z ⊆ simpleDomain sides (exterior sides) colour blue := by
    intro w hw
    apply (DistinctRepresentatives.mem_available _ _ _).mpr
    refine ⟨(DistinctRepresentatives.mem_available _ _ _).mpr ⟨by simp,zOutside w hw⟩,?_⟩
    have no (i : Bool) (bad : w∈multiple sides (exterior sides) colour blue i) : False := by
      obtain ⟨a,ha,b,hb,diff,ea,eb⟩ := ((mem_multiple _ _ _ _ _ _).mp bad).2
      exact diff (zOneBlue w hw _ (memberPool _ _ ha) _ (memberPool _ _ hb) ea eb)
    intro bad
    exact (List.mem_append.mp bad).elim (no false) (no true)
  obtain ⟨P,bigQ,pDistinct,bigQDistinct,pIn,bigQIn,apart,oriented⟩ := nucleus
  let Q : Fin m → Fin (8*m+1) := fun i => bigQ i.castSucc
  have qDistinct : Function.Injective Q := by
    intro i j same
    exact Fin.ext (congrArg (fun i : Fin (m+1) => i.val) (bigQDistinct same))
  have qIn (i : Fin m) : Q i∈sides side := bigQIn i.castSucc
  have pqApart : ∀ i j,P i≠Q j := fun i j => apart i j.castSucc
  have pInPool (i) : P i∈pool sides := memberPool side (P i) (pIn i)
  have qInPool (i) : Q i∈pool sides := memberPool side (Q i) (qIn i)
  have outsideNucleus : ∀ w∈Z,∀ i,P i≠w ∧ Q i≠w := by
    intro w hw i
    exact ⟨fun same => zOutside w hw (same ▸ pInPool i),
      fun same => zOutside w hw (same ▸ qInPool i)⟩
  have withinPool (x) (member : InCut P Q x) : x∈pool sides := by
    rcases member with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · exact pInPool i
    · exact qInPool i
  have oneBlue : ∀ w∈Z,∀ a b,InCut P Q a → InCut P Q b →
      colour w a=blue → colour w b=blue → a=b := by
    intro w hw a b ha hb
    exact zOneBlue w hw a (withinPool a ha) b (withinPool b hb)
  have build (c d : Fin 3) (cd : c≠d) (cb : c≠blue) (db : d≠blue)
      (orientation : (c=red ∧ d=green) ∨ (c=green ∧ d=red))
      (pClique : ∀ i k,i≠k → colour (P i) (P k)=c)
      (qClique : ∀ i k,i≠k → colour (Q i) (Q k)=c)
      (cut : ∀ i k,colour (P i) (Q k)=d) :
      Nonempty (Data colour red green blue sides side m) := by
    obtain ⟨kept,label,keptDistinct,subset,loss,typed⟩ :=
      NucleusTypedReserve.recruit_after_one_exception (by omega) colour symmetric c d blue cd cb db
        P Q pDistinct qDistinct pqApart pClique qClique cut Z zDistinct outsideNucleus oneBlue cycleFree
    exact ⟨{
      P := P
      Q := Q
      cliqueColour := c
      cutColour := d
      orientation := orientation
      cliqueCutDistinct := cd
      cliqueBlueDistinct := cb
      cutBlueDistinct := db
      sideApart := layerApart side
      otherDistinct := layerDistinct (!side)
      otherIndependent := layerIndependent (!side)
      pDistinct := pDistinct
      qDistinct := qDistinct
      apart := pqApart
      pIn := pIn
      qIn := qIn
      pClique := pClique
      qClique := qClique
      cut := cut
      witnesses := kept
      labels := label
      witnessDistinct := keptDistinct
      witnessSubset := fun _ hw=>simple (subset hw)
      stock := by omega
      outside := fun w hw => zOutside w (subset hw)
      oneBlue := fun w hw => zOneBlue w (subset hw)
      contactTypes := typed }⟩
  rcases oriented with redNucleus | greenNucleus
  · exact build red green rg rb gb (Or.inl ⟨rfl,rfl⟩) redNucleus.1
      (fun i k different => redNucleus.2.1 i.castSucc k.castSucc (by
        intro same;exact different (Fin.ext (congrArg (fun t : Fin (m+1) => t.val) same))))
      (fun i k => redNucleus.2.2 i k.castSucc)
  · exact build green red (Ne.symm rg) gb rb (Or.inr ⟨rfl,rfl⟩) greenNucleus.1
      (fun i k different => greenNucleus.2.1 i.castSucc k.castSucc (by
        intro same;exact different (Fin.ext (congrArg (fun t : Fin (m+1) => t.val) same))))
      (fun i k => greenNucleus.2.2 i k.castSucc)


theorem impossible {m : Nat} (large : 12≤m)
    (colour : Erdos556.EdgeColouring (8*m+1)) (symmetric : ∀ x y,colour x y=colour y x)
    (blue : Fin 3) (absence : ¬MonochromaticCycle (2*m+1) colour)
    (A B Z : List (Fin (8*m+1))) (aD : A.Nodup) (bD : B.Nodup) (zD : Z.Nodup)
    (aL : 3*m+1≤A.length) (bL : 2*m+4≤B.length) (zL : m+5≤Z.length)
    (aI : ∀ x∈A,∀ y∈A,x≠y→colour x y≠blue)
    (bI : ∀ x∈B,∀ y∈B,x≠y→colour x y≠blue)
    (apart : ∀ x∈A,∀ y∈B,x≠y)
    (out : ∀ w∈Z,w∉A++B)
    (one : ∀ w∈Z,∀ x∈A++B,∀ y∈A++B,colour w x=blue→colour w y=blue→x=y) : False := by
  classical
  let sides := fun b : Bool=>if b then B else A
  have layerApart : ∀ i,∀ x∈sides i,∀ y∈sides (!i),x≠y := by
    intro i
    cases i
    · exact apart
    exact fun x hx y hy=>Ne.symm (apart y hy x hx)
  have layerIndependent : ∀ i,∀ x∈sides i,∀ y∈sides i,x≠y→colour x y≠blue := by
    intro i
    cases i
    · exact aI
    exact bI
  have eachDistinct : ∀ i,(sides i).Nodup := by
    intro i
    cases i
    · exact aD
    exact bD
  obtain ⟨red,green,rg,rb,gb⟩ := UniformOddTail.palette blue
  have palette : ∀ x∈A,∀ y∈A,x≠y → colour x y=red ∨ colour x y=green := by
    intro x hx y hy different
    exact CleanedBluePalette.remaining_two_colours red green blue _ rg rb gb (aI x hx y hy different)
  have nucleus : ActualTailJFromSparse.NucleusIn colour red green A m :=
    NucleusRecruitment.nucleus_from_actual_list_under_consecutive_upper (by omega : 2≤m)
      (AlternatingCycleWindow.upper_of_six (by omega)) _ aD (by omega)
      colour symmetric red green palette absence
  obtain ⟨frame⟩ := build large colour symmetric red green blue rg rb gb absence sides false
    eachDistinct layerApart layerIndependent Z zD zL out one nucleus
  by_cases both : ∀ bit,3≤(frame.classList bit).length
  · exact OddNucleusSmallShoreReturn.impossible_when_both_types_large (by omega : 6≤m)
      frame symmetric absence bL both
  push Not at both
  obtain ⟨bit,small⟩ := both
  have classPartition : (frame.classList bit).length+(frame.classList (!bit)).length =
      frame.witnesses.length := by
    have total := NucleusTypedReserve.classes_partition_lengths frame.witnesses frame.labels
    cases bit
    · exact total
    · change (frame.classList true).length+(frame.classList false).length=frame.witnesses.length
      rw [Nat.add_comm]
      exact total
  have stock := frame.stock
  obtain ⟨T⟩ := OddNucleusSmallShoreReturn.prepare_small_frame frame (by omega : 6≤m)
    symmetric absence bL (!bit) (by omega)
  exact absence (OddNucleusSmallShoreReturn.cycle T (by omega : 12≤m) symmetric)

#print axioms impossible
end Erdos556External.OddSmallWitnessFrame
