module
import all Erdos556External.UniformOddTail
import all Erdos556External.CoupledLayerLengths291

/-! R67 PRESELECTED CANDIDATE, not kernel-admitted. Christian Hissibini.
The lower291 domain must be proved by the actual terms below; this file
changes no original798 source or historical receipt. Structural helpers
are not progress units. Selected consumer: ActualSaturatedStage291.recruit. -/
/-! Private necessary support for the selected ActualSaturatedStage291.recruit.
Christian Hissibini. Candidate only: no admission or progress unit.
The old1499 statements and frozen r85 sources are preserved.
-/
namespace Erdos556External.CoupledNucleusFrame291
open Erdos556 BipartiteLayerTransport ActualBipartiteLayers SaturatedExterior
open RamseyC9 CompleteCutPaths NucleusWitnessTypes ActualNucleusWitnessFrame SparseSimpleWitnesses
set_option autoImplicit false
theorem at_actual_stop {m j : Nat} (tail : 291≤m)
    (initial : Bool → List (Fin (8*m+1)))
    (colour : Erdos556.EdgeColouring (8*m+1)) (symmetric : ∀ x y,colour x y=colour y x) (blue : Fin 3)
    (initialPaths : ExactPaths (fun x y => colour x y=blue) initial 6 (2*m-1))
    (initialDistinct : ∀ i,(initial i).Nodup)
    (initialApart : ∀ i,∀ x∈initial i,∀ y∈initial (!i),x≠y)
    (initialIndependent : ∀ i,∀ x∈initial i,∀ y∈initial i,x≠y → colour x y≠blue)
    (cycleFree : ¬MonochromaticCycle (2*m+1) colour)
    (budget : j≤CoupledLayerLengths291.sourceSteps m)
    (cutCap : (pool (stage initial colour blue j)).length<7*m-4)
    (sparse : (pool (stage initial colour blue (j+1))).length-
      (pool (stage initial colour blue j)).length≤1) :
    (reserve initial colour blue j).Nodup ∧ m+5≤(reserve initial colour blue j).length ∧
      reserve initial colour blue j ⊆ exterior (stage initial colour blue j) ∧
      (∀ x∈reserve initial colour blue j,x∉pool (stage initial colour blue j)) ∧
      ∀ x∈reserve initial colour blue j,∀ a∈pool (stage initial colour blue j),
        ∀ b∈pool (stage initial colour blue j),colour x a=blue → colour x b=blue → a=b := by
  have room : 6+2*j≤2*m-4 := by unfold CoupledLayerLengths291.sourceSteps at budget;omega
  obtain ⟨distinct,apart,_,paths⟩ := clean_actual_layers (by omega) initial colour symmetric blue
    initialPaths initialDistinct initialApart initialIndependent (by omega) cycleFree j (by omega)
  let sides := stage initial colour blue j
  let ext := exterior sides
  let removed := multiple sides ext colour blue false++multiple sides ext colour blue true
  have cutDistinct : (pool sides).Nodup := List.nodup_append.mpr ⟨distinct false,distinct true,apart false⟩
  have extDistinct : ext.Nodup := (List.nodup_finRange _).filter _
  have outside : ∀ x∈ext,x∉pool sides :=
    fun x hx => ((DistinctRepresentatives.mem_available x (List.finRange _) _).mp hx).2
  have info := simple_domain_data (by omega) sides ext extDistinct apart outside colour symmetric blue
    paths (by omega) (Nat.le_refl _) cycleFree
  have total := (exterior_partition sides cutDistinct).length_eq
  change (pool sides++ext).length=(List.finRange (8*m+1)).length at total
  simp only [List.length_append,List.length_finRange] at total
  have growth := exact_growth initial colour blue j
  change (pool (stage initial colour blue (j+1))).length=(pool sides).length+removed.length at growth
  change (pool (stage initial colour blue (j+1))).length-(pool sides).length≤1 at sparse
  have few : removed.length≤1 := by omega
  change (pool sides).length<7*m-4 at cutCap
  have counted := info.2.2.1
  change ext.length≤(simpleDomain sides ext colour blue).length+removed.length at counted
  have stock : m+5≤(simpleDomain sides ext colour blue).length := by omega
  exact ⟨info.1,stock,info.2.1,info.2.2.2.1,info.2.2.2.2⟩


theorem at_actual_nucleus {m j : Nat} (tail : 291≤m)
    (initial : Bool → List (Fin (8*m+1)))
    (colour : Erdos556.EdgeColouring (8*m+1)) (symmetric : ∀ x y,colour x y=colour y x)
    (red green blue : Fin 3) (rg : red≠green) (rb : red≠blue) (gb : green≠blue)
    (initialPaths : ExactPaths (fun x y => colour x y=blue) initial 6 (2*m-1))
    (initialDistinct : ∀ i,(initial i).Nodup)
    (initialApart : ∀ i,∀ x∈initial i,∀ y∈initial (!i),x≠y)
    (initialIndependent : ∀ i,∀ x∈initial i,∀ y∈initial i,x≠y → colour x y≠blue)
    (cycleFree : ¬MonochromaticCycle (2*m+1) colour)
    (budget : j≤CoupledLayerLengths291.sourceSteps m)
    (cutCap : (pool (stage initial colour blue j)).length<7*m-4)
    (sparse : (pool (stage initial colour blue (j+1))).length-
      (pool (stage initial colour blue j)).length≤1)
    (side : Bool)
    (nucleus : ActualTailJFromSparse.NucleusIn colour red green (stage initial colour blue j side) m) :
    Nonempty (Data colour red green blue (stage initial colour blue j) side m) := by
  obtain ⟨P,bigQ,pDistinct,bigQDistinct,pIn,bigQIn,apart,oriented⟩ := nucleus
  let Q : Fin m → Fin (8*m+1) := fun i => bigQ i.castSucc
  have qDistinct : Function.Injective Q := by
    intro i k same
    have values := congrArg Fin.val (bigQDistinct same)
    exact Fin.ext values
  have qIn (i) : Q i∈stage initial colour blue j side := bigQIn i.castSucc
  have pqApart : ∀ i k,P i≠Q k := fun i k => apart i k.castSucc
  let sides := stage initial colour blue j
  let Z := SparseSimpleWitnesses.reserve initial colour blue j
  obtain ⟨zDistinct,zStock,zIn,zOutside,zOneBlue⟩ := CoupledNucleusFrame291.at_actual_stop tail
    initial colour symmetric blue initialPaths initialDistinct initialApart initialIndependent
    cycleFree budget cutCap sparse
  change m+5≤Z.length at zStock
  have room : 6+2*j≤2*m-4 := by unfold CoupledLayerLengths291.sourceSteps at budget;omega
  obtain ⟨layerDistinct,layerApart,layerIndependent,_⟩ := clean_actual_layers (by omega) initial colour symmetric blue
    initialPaths initialDistinct initialApart initialIndependent (by omega) cycleFree j (by omega)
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


#check at_actual_nucleus
#print axioms at_actual_nucleus
end Erdos556External.CoupledNucleusFrame291
