module
import all Erdos556External.SparseSimpleWitnesses
import all Erdos556External.NucleusAnchorRestrictions

/-! Private #556, Christian Hissibini. r85 BLOC1: connect the actual
canonical stopping-stage nucleus to the canonical simple reserve, discard
at most one real double-brancher, and recruit its actual contact types.
The frame is not a completed nucleus return. Candidate support only.
-/
namespace Erdos556External.ActualNucleusWitnessFrame
open Erdos556 BipartiteLayerTransport ActualBipartiteLayers SaturatedExterior
open RamseyC9 CompleteCutPaths NucleusWitnessTypes
set_option autoImplicit false

structure Data {N : Nat} (colour : Erdos556.EdgeColouring N) (red green blue : Fin 3)
    (sides : Bool → List (Fin N)) (side : Bool) (m : Nat) where
  P : Fin m → Fin N
  Q : Fin m → Fin N
  cliqueColour : Fin 3
  cutColour : Fin 3
  orientation : (cliqueColour=red ∧ cutColour=green) ∨ (cliqueColour=green ∧ cutColour=red)
  cliqueCutDistinct : cliqueColour≠cutColour
  cliqueBlueDistinct : cliqueColour≠blue
  cutBlueDistinct : cutColour≠blue
  sideApart : ∀ a∈sides side,∀ b∈sides (!side),a≠b
  otherDistinct : (sides (!side)).Nodup
  otherIndependent : ∀ a∈sides (!side),∀ b∈sides (!side),a≠b → colour a b≠blue
  pDistinct : Function.Injective P
  qDistinct : Function.Injective Q
  apart : ∀ i j,P i≠Q j
  pIn : ∀ i,P i∈sides side
  qIn : ∀ i,Q i∈sides side
  pClique : ∀ i j,i≠j → colour (P i) (P j)=cliqueColour
  qClique : ∀ i j,i≠j → colour (Q i) (Q j)=cliqueColour
  cut : ∀ i j,colour (P i) (Q j)=cutColour
  witnesses : List (Fin N)
  labels : Fin N → Bool
  witnessDistinct : witnesses.Nodup
  witnessSubset : witnesses ⊆ simpleDomain sides (exterior sides) colour blue
  stock : m+4≤witnesses.length
  outside : ∀ w∈witnesses,w∉pool sides
  oneBlue : ∀ w∈witnesses,∀ a∈pool sides,∀ b∈pool sides,
    colour w a=blue → colour w b=blue → a=b
  contactTypes : ∀ w∈witnesses,ContactType colour cliqueColour cutColour P Q w (labels w)

theorem at_actual_nucleus {m j : Nat} (tail : 1499≤m)
    (initial : Bool → List (Fin (8*m+1)))
    (colour : Erdos556.EdgeColouring (8*m+1)) (symmetric : ∀ x y,colour x y=colour y x)
    (red green blue : Fin 3) (rg : red≠green) (rb : red≠blue) (gb : green≠blue)
    (initialPaths : ExactPaths (fun x y => colour x y=blue) initial 6 (2*m-1))
    (initialDistinct : ∀ i,(initial i).Nodup)
    (initialApart : ∀ i,∀ x∈initial i,∀ y∈initial (!i),x≠y)
    (initialIndependent : ∀ i,∀ x∈initial i,∀ y∈initial i,x≠y → colour x y≠blue)
    (cycleFree : ¬MonochromaticCycle (2*m+1) colour)
    (budget : j≤TailLayerLengths.sourceSteps m)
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
  obtain ⟨zDistinct,zStock,zIn,zOutside,zOneBlue⟩ := SparseSimpleWitnesses.at_actual_stop tail
    initial colour symmetric blue initialPaths initialDistinct initialApart initialIndependent
    cycleFree budget cutCap sparse
  change m+5≤Z.length at zStock
  have room : 6+2*j≤2*m-4 := by unfold TailLayerLengths.sourceSteps at budget;omega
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

namespace Data
variable {N m : Nat} {colour : Erdos556.EdgeColouring N} {red green blue : Fin 3}
  {sides : Bool → List (Fin N)} {side : Bool}

def classList (F : Data colour red green blue sides side m) (bit : Bool) : List (Fin N) :=
  NucleusTypedReserve.classMembers F.witnesses F.labels bit

theorem type_at (F : Data colour red green blue sides side m) (bit : Bool)
    (w : Fin N) (hw : w∈F.classList bit) :
    ContactType colour F.cliqueColour F.cutColour F.P F.Q w bit := by
  have member := (NucleusTypedReserve.mem_class F.witnesses F.labels bit w).mp hw
  have typed := F.contactTypes w member.1
  rw [member.2] at typed
  exact typed

theorem witness_at (F : Data colour red green blue sides side m) (bit : Bool)
    (w : Fin N) (hw : w∈F.classList bit) : w∈F.witnesses :=
  ((NucleusTypedReserve.mem_class F.witnesses F.labels bit w).mp hw).1

private theorem side_mem_pool (s : Bool) (w : Fin N) (hw : w∈sides s) : w∈pool sides := by
  cases s
  · exact List.mem_append_left _ hw
  · exact List.mem_append_right _ hw

theorem in_pool (F : Data colour red green blue sides side m) (w : Fin N)
    (hw : InCut F.P F.Q w) : w∈pool sides := by
  rcases hw with ⟨i,rfl⟩ | ⟨i,rfl⟩
  · exact side_mem_pool side _ (F.pIn i)
  · exact side_mem_pool side _ (F.qIn i)

theorem witness_outside_cut (F : Data colour red green blue sides side m)
    (w : Fin N) (hw : w∈F.witnesses) : ¬InCut F.P F.Q w :=
  fun member => F.outside w hw (F.in_pool w member)

theorem anchor_outside_cut (F : Data colour red green blue sides side m)
    (a : Fin N) (ha : a∈sides (!side)) : ¬InCut F.P F.Q a := by
  intro member
  rcases member with ⟨i,atP⟩ | ⟨i,atQ⟩
  · exact F.sideApart _ (F.pIn i) a ha atP.symm
  · exact F.sideApart _ (F.qIn i) a ha atQ.symm

theorem anchor_ne_witness (F : Data colour red green blue sides side m)
    (a : Fin N) (ha : a∈sides (!side)) (w : Fin N) (hw : w∈F.witnesses) : a≠w := by
  intro same
  exact F.outside w hw (same ▸ side_mem_pool (!side) a ha)

theorem one_green_type_per_anchor (F : Data colour red green blue sides side m) (four : 4≤m)
    (symmetric : ∀ x y,colour x y=colour y x)
    (cycleFree : ¬MonochromaticCycle (2*m+1) colour)
    (a : Fin N) (ha : a∈sides (!side))
    (x : Fin N) (hx : x∈F.classList false) (y : Fin N) (hy : y∈F.classList true)
    (first : colour a x=F.cutColour) (last : colour a y=F.cutColour) : False := by
  have different : x≠y := NucleusTypedReserve.classes_disjoint F.witnesses F.labels x hx y hy
  have xIn := F.witness_at false x hx
  have yIn := F.witness_at true y hy
  exact cycleFree (NucleusAnchorRestrictions.cycle_from_anchor_meeting_both_types four colour symmetric
    F.cliqueColour F.cutColour F.P F.Q F.pDistinct F.qDistinct F.apart F.cut x y different
    (F.witness_outside_cut x xIn) (F.witness_outside_cut y yIn)
    (F.type_at false x hx) (F.type_at true y hy) a (F.anchor_outside_cut a ha)
    (F.anchor_ne_witness a ha x xIn) (F.anchor_ne_witness a ha y yIn) first last)

def Rich (F : Data colour red green blue sides side m) (bit : Bool) (a : Fin N) : Prop :=
  ∃ x∈F.classList bit,∃ y∈F.classList bit,x≠y ∧ colour a x=F.cutColour ∧ colour a y=F.cutColour

theorem rich_anchors_red (F : Data colour red green blue sides side m) (four : 4≤m)
    (symmetric : ∀ x y,colour x y=colour y x)
    (cycleFree : ¬MonochromaticCycle (2*m+1) colour) (bit : Bool)
    (a : Fin N) (ha : a∈sides (!side)) (b : Fin N) (hb : b∈sides (!side))
    (different : a≠b) (aRich : F.Rich bit a) (bRich : F.Rich bit b) :
    colour a b=F.cliqueColour := by
  obtain ⟨x,hx,_,_,_,first,_⟩ := aRich
  obtain ⟨y,hy,z,hz,yz,byy,bz⟩ := bRich
  have choice : ∃ w∈F.classList bit,x≠w ∧ colour b w=F.cutColour := by
    by_cases same : x=y
    · exact ⟨z,hz,(by rw [same];exact yz),bz⟩
    · exact ⟨y,hy,same,byy⟩
  obtain ⟨w,hw,xw,last⟩ := choice
  have xIn := F.witness_at bit x hx
  have wIn := F.witness_at bit w hw
  have noGreen : colour a b≠F.cutColour := by
    intro middle
    exact cycleFree (NucleusAnchorRestrictions.cycle_from_two_green_anchors_in_same_type four
      colour symmetric F.cliqueColour F.cutColour F.P F.Q F.pDistinct F.qDistinct F.apart F.cut
      x w xw (F.witness_outside_cut x xIn) (F.witness_outside_cut w wIn) bit
      (F.type_at bit x hx) (F.type_at bit w hw) a b different
      (F.anchor_outside_cut a ha) (F.anchor_outside_cut b hb)
      (F.anchor_ne_witness a ha x xIn) (F.anchor_ne_witness a ha w wIn)
      (F.anchor_ne_witness b hb x xIn) (F.anchor_ne_witness b hb w wIn) first last middle)
  exact (CleanedBluePalette.remaining_two_colours F.cliqueColour F.cutColour blue _ F.cliqueCutDistinct
    F.cliqueBlueDistinct F.cutBlueDistinct (F.otherIndependent a ha b hb different)).resolve_right noGreen

theorem no_green_opposite (F : Data colour red green blue sides side m) (four : 4≤m)
    (symmetric : ∀ x y,colour x y=colour y x)
    (cycleFree : ¬MonochromaticCycle (2*m+1) colour) (bit : Bool)
    (a : Fin N) (ha : a∈sides (!side)) (rich : F.Rich bit a)
    (w : Fin N) (hw : w∈F.classList (!bit)) : colour a w≠F.cutColour := by
  obtain ⟨x,hx,_,_,_,edge,_⟩ := rich
  intro greenEdge
  cases bit with
  | false => exact F.one_green_type_per_anchor four symmetric cycleFree a ha x hx w hw edge greenEdge
  | true => exact F.one_green_type_per_anchor four symmetric cycleFree a ha w hw x hx greenEdge edge

noncomputable def richList (F : Data colour red green blue sides side m) (bit : Bool) : List (Fin N) := by
  classical
  exact (sides (!side)).filter (fun a => decide (F.Rich bit a))

theorem rich_order_bound (F : Data colour red green blue sides side m) (four : 4≤m)
    (symmetric : ∀ x y,colour x y=colour y x)
    (cycleFree : ¬MonochromaticCycle (2*m+1) colour) (bit : Bool)
    (otherStock : 2≤(F.classList (!bit)).length) : (F.richList bit).length≤m-2 := by
  classical
  apply Classical.byContradiction
  intro tooLarge
  have stock : m-1≤(F.richList bit).length := by omega
  let A : Fin (m-1) → Fin N := fun i => BoolDomainTransport.label (F.richList bit) ⟨i.val,by omega⟩
  have aDistinct : Function.Injective A := by
    intro i k same
    have listDistinct : (F.richList bit).Nodup := F.otherDistinct.filter _
    have labels := BoolDomainTransport.label_injective _ listDistinct same
    exact Fin.ext (congrArg (fun t : Fin (F.richList bit).length => t.val) labels)
  have aIn (i) : A i∈sides (!side) ∧ F.Rich bit (A i) := by
    have member : A i∈F.richList bit := List.getElem_mem _
    have split := List.mem_filter.mp member
    exact ⟨split.1,of_decide_eq_true split.2⟩
  let R := other F.P F.Q bit
  have rDistinct : Function.Injective R := by cases bit <;> first | exact F.qDistinct | exact F.pDistinct
  have rIn (i) : R i∈sides side := by cases bit <;> first | exact F.qIn i | exact F.pIn i
  have rInCut (i) : InCut F.P F.Q (R i) := by
    cases bit
    · exact Or.inr ⟨i,rfl⟩
    · exact Or.inl ⟨i,rfl⟩
  have rClique : ∀ i k,i≠k → colour (R i) (R k)=F.cliqueColour := by
    cases bit <;> first | exact F.qClique | exact F.pClique
  let xs := F.classList (!bit)
  have xsStock : 2≤xs.length := otherStock
  let x : Fin N := BoolDomainTransport.label xs ⟨0,by omega⟩
  let y : Fin N := BoolDomainTransport.label xs ⟨1,by omega⟩
  have xsDistinct : xs.Nodup := F.witnessDistinct.filter _
  have different : x≠y := by
    intro same
    have indices := BoolDomainTransport.label_injective xs xsDistinct same
    have values := congrArg Fin.val indices
    change 0=1 at values
    omega
  have xIn : x∈F.classList (!bit) := List.getElem_mem _
  have yIn : y∈F.classList (!bit) := List.getElem_mem _
  have witnessMember (w) (hw : w=x ∨ w=y) : w∈F.classList (!bit) := by
    rcases hw with rfl | rfl <;> assumption
  have noGreen (w) (hw : w∈F.classList (!bit)) (u)
      (hu : InCut A R u) : colour w u≠F.cutColour := by
    rcases hu with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · rw [symmetric w (A i)]
      exact F.no_green_opposite four symmetric cycleFree bit (A i) (aIn i).1 (aIn i).2 w hw
    · have typed := (F.type_at (!bit) w hw).1 i
      cases bit <;> simpa [R,other,own] using typed
  have inPool (u) (hu : InCut A R u) : u∈pool sides := by
    rcases hu with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · exact side_mem_pool (!side) _ (aIn i).1
    · exact side_mem_pool side _ (rIn i)
  have fewExceptions : ∀ w,w=x ∨ w=y → ∀ u v,InCut A R u → InCut A R v →
      colour w u≠F.cliqueColour → colour w v≠F.cliqueColour → u=v := by
    intro w hw u v hu hv notRedU notRedV
    have wIn := witnessMember w hw
    have blueU := (CleanedBluePalette.remaining_two_colours F.cliqueColour blue F.cutColour _
      F.cliqueBlueDistinct F.cliqueCutDistinct (Ne.symm F.cutBlueDistinct) (noGreen w wIn u hu)).resolve_left notRedU
    have blueV := (CleanedBluePalette.remaining_two_colours F.cliqueColour blue F.cutColour _
      F.cliqueBlueDistinct F.cliqueCutDistinct (Ne.symm F.cutBlueDistinct) (noGreen w wIn v hv)).resolve_left notRedV
    exact F.oneBlue w (F.witness_at (!bit) w wIn) u (inPool u hu) v (inPool v hv) blueU blueV
  have actual := NucleusWitnessCycle.cycle_from_real_cliques_and_almost_complete_witnesses four
    colour symmetric F.cliqueColour A R aDistinct rDistinct
    (fun i k => Ne.symm (F.sideApart _ (rIn k) _ (aIn i).1))
    (fun i k neq => F.rich_anchors_red four symmetric cycleFree bit _ (aIn i).1 _ (aIn k).1
      (fun same => neq (aDistinct same)) (aIn i).2 (aIn k).2) rClique x y different
    (fun i => ⟨F.anchor_ne_witness _ (aIn i).1 x (F.witness_at (!bit) x xIn),
      F.anchor_ne_witness _ (aIn i).1 y (F.witness_at (!bit) y yIn)⟩)
    (fun i => ⟨fun same => F.witness_outside_cut x (F.witness_at (!bit) x xIn) (same ▸ rInCut i),
      fun same => F.witness_outside_cut y (F.witness_at (!bit) y yIn) (same ▸ rInCut i)⟩)
    fewExceptions
  exact cycleFree actual

end Data

#check at_actual_nucleus
#check Data.one_green_type_per_anchor
#check Data.rich_anchors_red
#check Data.rich_order_bound
end Erdos556External.ActualNucleusWitnessFrame
