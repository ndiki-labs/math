module
import all Erdos556External.ActualNucleusWitnessFrame
import Mathlib.Data.Fintype.Card

/-! Private #556, Christian Hissibini. r85 BLOC1, two large types:
at most three anchors outside the rich class have fewer than two red
neighbours in a type. Choose three actual witnesses once. Every failing
anchor has a blue edge to one of them, and each witness has at most one
blue anchor in the WHOLE actual pool. No fractional estimate supplied.
-/
namespace Erdos556External.NucleusBadAnchorBound
open RamseyC9 ActualNucleusWitnessFrame NucleusWitnessTypes
set_option autoImplicit false

variable {N m : Nat} {colour : Erdos556.EdgeColouring N} {red green blue : Fin 3}
  {sides : Bool → List (Fin N)} {side : Bool}

def RedTwo (F : Data colour red green blue sides side m) (bit : Bool) (a : Fin N) : Prop :=
  ∃ x∈F.classList bit,∃ y∈F.classList bit,x≠y ∧ colour a x=F.cliqueColour ∧ colour a y=F.cliqueColour

noncomputable def badList (F : Data colour red green blue sides side m) (bit : Bool) : List (Fin N) := by
  classical
  exact (sides (!side)).filter (fun a => decide (¬F.Rich bit a ∧ ¬RedTwo F bit a))

theorem at_most_three (F : Data colour red green blue sides side m)
    (symmetric : ∀ x y,colour x y=colour y x) (bit : Bool)
    (stock : 3≤(F.classList bit).length) : (badList F bit).length≤3 := by
  classical
  let C := F.classList bit
  have cStock : 3≤C.length := stock
  let W : Fin 3 → Fin N := fun i => BoolDomainTransport.label C ⟨i.val,by have := i.isLt;omega⟩
  have wIn (i) : W i∈F.classList bit := List.getElem_mem _
  have wDistinct : Function.Injective W := by
    intro i j same
    have cd : C.Nodup := F.witnessDistinct.filter _
    have indices := BoolDomainTransport.label_injective C cd same
    exact Fin.ext (congrArg (fun t : Fin C.length => t.val) indices)
  have blueContact (a : Fin N) (member : a∈badList F bit) : ∃ i : Fin 3,colour a (W i)=blue := by
    have fields := List.mem_filter.mp member
    have bad : ¬F.Rich bit a ∧ ¬RedTwo F bit a := of_decide_eq_true fields.2
    have redUnique : ∀ i j,colour a (W i)=F.cliqueColour → colour a (W j)=F.cliqueColour → i=j := by
      intro i j first last
      apply Classical.byContradiction
      intro different
      exact bad.2 ⟨W i,wIn i,W j,wIn j,(fun same => different (wDistinct same)),first,last⟩
    have greenUnique : ∀ i j,colour a (W i)=F.cutColour → colour a (W j)=F.cutColour → i=j := by
      intro i j first last
      apply Classical.byContradiction
      intro different
      exact bad.1 ⟨W i,wIn i,W j,wIn j,(fun same => different (wDistinct same)),first,last⟩
    obtain ⟨pick,_,edges⟩ := green_contacts_from_two_exception_colours (by decide : 2≤3)
      colour F.cliqueColour blue F.cutColour F.cliqueBlueDistinct F.cliqueCutDistinct
      (Ne.symm F.cutBlueDistinct) W a redUnique greenUnique
    exact ⟨pick 0,edges 0⟩
  let A : Fin (badList F bit).length → Fin N := BoolDomainTransport.label (badList F bit)
  have aMember (i) : A i∈badList F bit := List.getElem_mem _
  have aIn (i) : A i∈sides (!side) := (List.mem_filter.mp (aMember i)).1
  have aPool (i) : A i∈Erdos556External.BipartiteLayerTransport.pool sides := by
    cases side
    · exact List.mem_append_right _ (aIn i)
    · exact List.mem_append_left _ (aIn i)
  let pick : Fin (badList F bit).length → Fin 3 := fun i => Classical.choose (blueContact (A i) (aMember i))
  have picked (i) : colour (A i) (W (pick i))=blue := Classical.choose_spec (blueContact (A i) (aMember i))
  have injective : Function.Injective pick := by
    intro i j same
    have first : colour (W (pick i)) (A i)=blue := (symmetric _ _).trans (picked i)
    have last : colour (W (pick i)) (A j)=blue := by rw [same];exact (symmetric _ _).trans (picked j)
    have actualAnchors := F.oneBlue _ (F.witness_at bit _ (wIn (pick i))) _ (aPool i) _ (aPool j) first last
    have ad : (badList F bit).Nodup := F.otherDistinct.filter _
    exact BoolDomainTransport.label_injective _ ad actualAnchors
  have cardinal := Fintype.card_le_of_injective pick injective
  simpa only [Fintype.card_fin] using cardinal

#check at_most_three

theorem recruit_two_good_anchors (F : Data colour red green blue sides side m) (tail : 1499≤m)
    (symmetric : ∀ x y,colour x y=colour y x)
    (cycleFree : ¬Erdos556.MonochromaticCycle (2*m+1) colour)
    (largeSide : 23*m<10*(sides (!side)).length)
    (stocks : ∀ bit,3≤(F.classList bit).length) :
    ∃ anchors : Fin 2 → Fin N,Function.Injective anchors ∧
      (∀ i,anchors i∈sides (!side)) ∧ ∀ i bit,RedTwo F bit (anchors i) := by
  classical
  have richBound (bit) : (F.richList bit).length≤m-2 :=
    F.rich_order_bound (by omega) symmetric cycleFree bit (by have := stocks (!bit);omega)
  have badBound (bit) : (badList F bit).length≤3 := at_most_three F symmetric bit (stocks bit)
  let blocked := F.richList false++F.richList true++badList F false++badList F true
  have cost : blocked.length≤2*m+2 := by
    have a0 := richBound false;have a1 := richBound true
    have b0 := badBound false;have b1 := badBound true
    simp only [blocked,List.length_append]
    omega
  let free := Erdos556.DistinctRepresentatives.available (sides (!side)) blocked
  have counted : (sides (!side)).length≤free.length+blocked.length :=
    Erdos556.DistinctRepresentatives.available_budget _ _ F.otherDistinct
  have freeStock : 2≤free.length := by omega
  let anchors : Fin 2 → Fin N := fun i => BoolDomainTransport.label free ⟨i.val,by have := i.isLt;omega⟩
  have members (i) : anchors i∈sides (!side) ∧ anchors i∉blocked := by
    have member : anchors i∈free := List.getElem_mem _
    exact (Erdos556.DistinctRepresentatives.mem_available _ _ _).mp member
  have injective : Function.Injective anchors := by
    intro i j same
    have fd : free.Nodup := F.otherDistinct.filter _
    have labels := BoolDomainTransport.label_injective free fd same
    exact Fin.ext (congrArg (fun t : Fin free.length => t.val) labels)
  have richInto (bit) (a) (member : a∈F.richList bit) : a∈blocked := by
    cases bit
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ member))
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ member))
  have badInto (bit) (a) (member : a∈badList F bit) : a∈blocked := by
    cases bit
    · exact List.mem_append_left _ (List.mem_append_right _ member)
    · exact List.mem_append_right _ member
  refine ⟨anchors,injective,fun i => (members i).1,?_⟩
  intro i bit
  have notRich : ¬F.Rich bit (anchors i) := by
    intro rich
    have member : anchors i∈F.richList bit := List.mem_filter.mpr ⟨(members i).1,decide_eq_true rich⟩
    exact (members i).2 (richInto bit _ member)
  apply Classical.byContradiction
  intro notRedTwo
  have bad : anchors i∈badList F bit :=
    List.mem_filter.mpr ⟨(members i).1,decide_eq_true ⟨notRich,notRedTwo⟩⟩
  exact (members i).2 (badInto bit _ bad)

#check recruit_two_good_anchors
end Erdos556External.NucleusBadAnchorBound
