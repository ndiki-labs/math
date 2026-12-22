module
import all Erdos556External.SourceParityRecruitment
import all Erdos556External.ParityEdgeCycle798

/-! Private #556, Christian Hissibini.
r85 coupled 798--1322 profile, and the parity recruitment lemma transferred
from the uniform four-reservoir source. Explicit cleaned-frame and clique
premises remain upstream. Parity marks and their attachments are recruited
here, then consumed by the already proved actual-cut three-connected chain.
-/
namespace Erdos556External.SourceParityAttachments798

open Erdos556 CommonNeighbourPools ReserveWindow798 LowBandStructure798

def cliqueCeiling (m : Nat) : Nat := (9*m+4)/5+1

def sideMarginB (m : Nat) : Bool := decide (m+cliqueCeiling m+2 ≤ minimumOrder m+134)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem side_margins_check : (List.range 525).all (fun i => sideMarginB (798+i))=true := by decide

theorem side_margin (m : Nat) (lower : 798 ≤ m) (upper : m ≤ 1322) :
    m+cliqueCeiling m+2 ≤ minimumOrder m+134 := by
  have checked := (List.all_eq_true.mp side_margins_check) (m-798) (List.mem_range.mpr (by omega))
  have inequality : 798+(m-798)+cliqueCeiling (798+(m-798))+2 ≤ minimumOrder (798+(m-798))+134 :=
    of_decide_eq_true checked
  simpa only [show 798+(m-798)=m by omega] using inequality

theorem distinct_attachments {N : Nat} (ws : List (Fin N)) (distinct : ws.Nodup)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (green : Fin 3) (a b : Fin N)
    (aDegree : 2 ≤ (neighbours ws colour green a).length)
    (bDegree : 2 ≤ (neighbours ws colour green b).length) :
    ∃ u ∈ ws,∃ v ∈ ws,u ≠ v ∧ colour b u=green ∧ colour v a=green := by
  obtain ⟨u,hu,_⟩ := ThreeTransitions.chooseFresh (neighbours ws colour green b) []
    (distinct.filter _) (by simp; omega)
  obtain ⟨v,hv,fresh⟩ := ThreeTransitions.chooseFresh (neighbours ws colour green a) [u]
    (distinct.filter _) (by simp; omega)
  have uInfo : u ∈ ws ∧ colour b u=green := by simpa [neighbours] using hu
  have vInfo : v ∈ ws ∧ colour a v=green := by simpa [neighbours] using hv
  refine ⟨u,uInfo.1,v,vInfo.1,?_,uInfo.2,(symmetric v a).trans vInfo.2⟩
  intro equal
  exact fresh (by simp [equal])

theorem cycle_from_cleaned_sides {N : Nat} (m : Nat) (lower : 798 ≤ m) (upper : m ≤ 1322)
    (sides : Fin 2 → List (Fin N)) (family : List (Fin N))
    (sidesDistinct : ∀ i,(sides i).Nodup) (familyDistinct : family.Nodup)
    (disjointSides : ∀ a ∈ sides 0,∀ b ∈ sides 1,a ≠ b)
    (witnessesOutside : ∀ i,∀ w ∈ family,∀ a ∈ sides i,w ≠ a)
    (manyWitnesses : m+3 ≤ family.length)
    (manySides : ∀ i,minimumOrder m+134 ≤ (sides i).length)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (red green : Fin 3)
    (internalPalette : ∀ i,∀ a ∈ sides i,∀ b ∈ sides i,a ≠ b → colour a b=red ∨ colour a b=green)
    (cutPalette : ∀ i,∀ a ∈ sides i,∀ w ∈ family,colour a w=red ∨ colour a w=green)
    (cliqueBound : ∀ i (xs : List (Fin N)) c,c=red ∨ c=green → xs.Nodup → xs ⊆ sides i →
      (∀ a ∈ xs,∀ b ∈ xs,a ≠ b → colour a b=c) → xs.length < cliqueCeiling m)
    (band : ∀ u ∈ family,1000*(sides 0++sides 1).length ≤
      2000*(neighbours (sides 0++sides 1) colour green u).length+740*m)
    (connected : LowBandDichotomy798.ThreeConnected (Strong (sides 0++sides 1) colour green 306) family) :
    MonochromaticCycle (2*m+1) colour := by
  classical
  by_cases cycle : MonochromaticCycle (2*m+1) colour
  · exact cycle
  · have sideSizes : ∀ i,m+cliqueCeiling m+2 ≤ (sides i).length := by
      intro i
      exact Nat.le_trans (side_margin m lower upper) (manySides i)
    obtain ⟨i,a,aIn,b,bIn,different,edge,aDegree,bDegree⟩ :=
      SourceParityRecruitment.exists_parity_edge (by omega) sides family sidesDistinct familyDistinct
        disjointSides witnessesOutside manyWitnesses sideSizes colour symmetric red green
        internalPalette cutPalette cliqueBound cycle
    obtain ⟨u,uIn,v,vIn,endsDistinct,startAttach,endAttach⟩ :=
      distinct_attachments family familyDistinct colour symmetric green a b aDegree bDegree
    have fullCutDistinct : (sides 0++sides 1).Nodup :=
      List.nodup_append.mpr ⟨sidesDistinct 0,sidesDistinct 1,disjointSides⟩
    have cutOrder : 2*(minimumOrder m+134) ≤ (sides 0++sides 1).length := by
      have first := manySides 0
      have second := manySides 1
      rw [List.length_append]
      omega
    have sideIncluded : ∀ j : Fin 2,sides j ⊆ sides 0++sides 1 := by
      intro j x hx
      have hj := j.isLt
      have cases : j.val=0 ∨ j.val=1 := by omega
      rcases cases with zero | one
      · have eq : j=0 := Fin.ext zero
        subst j
        exact List.mem_append_left _ hx
      · have eq : j=1 := Fin.ext one
        subst j
        exact List.mem_append_right _ hx
    have fullOutside : ∀ w ∈ family,∀ x ∈ sides 0++sides 1,w ≠ x := by
      intro w hw x hx
      rcases List.mem_append.mp hx with first | second
      · exact witnessesOutside 0 w hw x first
      · exact witnessesOutside 1 w hw x second
    exact ParityEdgeCycle798.cycle_from_parity_edge m lower upper
      (sides 0++sides 1) family fullCutDistinct familyDistinct colour symmetric green
      (by omega) band cutOrder connected fullOutside
      a b u v (sideIncluded i aIn) (sideIncluded i bIn) different edge
      uIn vIn endsDistinct startAttach endAttach

#check side_margins_check
#print axioms side_margins_check
#check side_margin
#print axioms side_margin
#check distinct_attachments
#print axioms distinct_attachments
#check cycle_from_cleaned_sides
#print axioms cycle_from_cleaned_sides

end Erdos556External.SourceParityAttachments798
