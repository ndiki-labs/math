module
import all Erdos556External.OddFixedActualLayerStop188
import all Erdos556External.OddNucleusSmallShoreReturn
import all Erdos556External.NucleusRecruitment

/-! Christian Hissibini, private. Recruit typed witnesses from the true
exterior of any stopped cut with its retained paths. The frame uses the
actual order cap and simple witness count at the common stopping threshold. -/
namespace Erdos556External.OddNucleusAtStop188

open Erdos556 RamseyC9 BipartiteLayerTransport ActualBipartiteLayers
open CompleteCutPaths NucleusWitnessTypes ActualNucleusWitnessFrame
open SaturatedExterior ExteriorPartitionBudget
open OddFixedActualLayerStop188
set_option autoImplicit false

theorem from_stop {m : Nat} (large : 87≤m)
    (colour : Erdos556.EdgeColouring (8*m+1)) (symmetric : ∀ x y,colour x y=colour y x)
    (red green blue : Fin 3) (rg : red≠green) (rb : red≠blue) (gb : green≠blue)
    (cycleFree : ¬MonochromaticCycle (2*m+1) colour) (S : Stop colour blue)
    (side : Bool) (nucleus : ActualTailJFromSparse.NucleusIn colour red green (S.sides side) m) :
    Nonempty (Data colour red green blue S.sides side m) := by
  classical
  let sides := S.sides
  let ext := exterior sides
  let Z := simpleDomain sides ext colour blue
  obtain ⟨P,bigQ,pDistinct,bigQDistinct,pIn,bigQIn,apart,oriented⟩ := nucleus
  let Q : Fin m → Fin (8*m+1) := fun i => bigQ i.castSucc
  have qDistinct : Function.Injective Q := by
    intro i j same
    exact Fin.ext (congrArg (fun i : Fin (m+1) => i.val) (bigQDistinct same))
  have qIn (i : Fin m) : Q i∈sides side := bigQIn i.castSucc
  have pqApart : ∀ i j,P i≠Q j := fun i j => apart i j.castSucc
  have split := List.nodup_append.mp S.distinct
  have layerDistinct : ∀ i,(sides i).Nodup := by
    intro i; cases i
    · exact split.1
    · exact split.2.1
  have layerApart : ∀ i,∀ x∈sides i,∀ y∈sides (!i),x≠y := by
    intro i x hx y hy
    cases i
    · exact split.2.2 x hx y hy
    · exact (split.2.2 y hy x hx).symm
  have layerIndependent := S.independent
  have room := S.room
  have cutCap := ActualLargeCutExclusion.order_bound (by omega : 6≤m)
    sides S.distinct colour symmetric blue layerIndependent S.paths (by omega)
    (Nat.le_refl _) cycleFree
    (ActualOddStableCap.stable_cap (by omega : 10≤m) (Nat.le_refl _)
      colour symmetric blue red green rb.symm gb.symm rg cycleFree)
  have extDistinct : ext.Nodup := (List.nodup_finRange _).filter _
  have extOutside : ∀ x∈ext,x∉pool sides :=
    fun x hx => ((DistinctRepresentatives.mem_available x (List.finRange _) _).mp hx).2
  obtain ⟨zDistinct,_,_,zOutside,zOneBlue⟩ := simple_domain_data (by omega : 2≤m)
    sides ext extDistinct layerApart extOutside colour symmetric blue S.paths (by omega) (Nat.le_refl _) cycleFree
  have total := (exterior_partition sides S.distinct).length_eq
  change (pool sides++ext).length=(List.finRange (8*m+1)).length at total
  simp only [List.length_append,List.length_finRange] at total
  have counted := (actual_partition sides ext colour blue).length_eq
  change (Z++multipleDomain sides ext colour blue).length=ext.length at counted
  simp only [List.length_append] at counted
  have few : (multipleDomain sides ext colour blue).length≤1 := S.few
  have zStock : m+5≤Z.length := by omega
  have memberPool (s : Bool) (x : Fin (8*m+1)) (member : x∈sides s) : x∈pool sides := by
    cases s
    · exact List.mem_append_left _ member
    · exact List.mem_append_right _ member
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
      witnessSubset := subset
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

theorem strong_shore_caps {m : Nat} (large : 87≤m)
    (colour : Erdos556.EdgeColouring (8*m+1)) (symmetric : ∀ x y,colour x y=colour y x)
    (blue : Fin 3) (absence : ¬MonochromaticCycle (2*m+1) colour) (S : Stop colour blue) :
    (∀ side,(S.sides side).length≤3*m) ∧ 2*m+1≤(exterior S.sides).length := by
  classical
  obtain ⟨red,green,rg,rb,gb⟩ := UniformOddTail.palette blue
  have split := List.nodup_append.mp S.distinct
  have eachDistinct : ∀ side,(S.sides side).Nodup := by
    intro side; cases side
    · exact split.1
    · exact split.2.1
  have strong : ∀ side,(S.sides side).length≤3*m := by
    intro side
    by_contra! big
    have palette : ∀ x∈S.sides side,∀ y∈S.sides side,x≠y → colour x y=red ∨ colour x y=green := by
      intro x hx y hy different
      exact CleanedBluePalette.remaining_two_colours red green blue _ rg rb gb
        (S.independent side x hx y hy different)
    have nucleus : ActualTailJFromSparse.NucleusIn colour red green (S.sides side) m :=
      NucleusRecruitment.nucleus_from_actual_list_under_consecutive_upper (by omega : 2≤m)
        (AlternatingCycleWindow.upper_of_six (by omega)) _ (eachDistinct side) (by omega)
        colour symmetric red green palette absence
    obtain ⟨frame⟩ := from_stop large colour symmetric red green blue rg rb gb absence S side nucleus
    by_cases both : ∀ bit,3≤(frame.classList bit).length
    · exact OddNucleusSmallShoreReturn.impossible_when_both_types_large (by omega : 6≤m)
        frame symmetric absence (S.shoreLower (!side)) both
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
      symmetric absence (S.shoreLower (!side)) (!bit) (by omega)
    exact absence (OddNucleusSmallShoreReturn.cycle T (by omega : 12≤m) symmetric)
  refine ⟨strong,?_⟩
  have partition := (exterior_partition S.sides S.distinct).length_eq
  simp only [pool,List.length_append,List.length_finRange] at partition
  have left := strong false
  have right := strong true
  omega

theorem shore_caps {m : Nat} (large : 87≤m)
    (colour : Erdos556.EdgeColouring (8*m+1)) (symmetric : ∀ x y,colour x y=colour y x)
    (blue : Fin 3) (absence : ¬MonochromaticCycle (2*m+1) colour) (S : Stop colour blue) :
    (∀ side,(S.sides side).length≤3*m+1) ∧ 2*m≤(exterior S.sides).length := by
  obtain ⟨sides,outside⟩ := strong_shore_caps large colour symmetric blue absence S
  exact ⟨fun i => (sides i).trans (by omega),by omega⟩

#print axioms from_stop
#print axioms strong_shore_caps
#print axioms shore_caps

end Erdos556External.OddNucleusAtStop188
