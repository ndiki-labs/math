module
import all Erdos556External.NucleusWitnessPaths

/-! Private #556, Christian Hissibini. r85 BLOC1 nucleus-return restrictions
derived from actual paths and actual closing edges. These are consumers of
the recruited witness types, not assumptions about their recruitment.
-/
namespace Erdos556External.NucleusAnchorRestrictions
open RamseyC9 CompleteCutPaths NucleusWitnessTypes NucleusWitnessPaths
set_option autoImplicit false

private theorem singleton_injective {N : Nat} (a : Fin N) :
    Function.Injective (fun _ : Fin 1 => a) := by
  intro i j _
  exact Fin.ext (by have := i.isLt;have := j.isLt;omega)

theorem cycle_from_anchor_meeting_both_types {N m : Nat} (four : 4≤m)
    (colour : Erdos556.EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (red green : Fin 3) (P Q : Fin m → Fin N)
    (pDistinct : Function.Injective P) (qDistinct : Function.Injective Q)
    (apart : ∀ i j,P i≠Q j) (cut : ∀ i j,colour (P i) (Q j)=green)
    (x y : Fin N) (different : x≠y)
    (awayX : ¬InCut P Q x) (awayY : ¬InCut P Q y)
    (xType : ContactType colour red green P Q x false)
    (yType : ContactType colour red green P Q y true)
    (a : Fin N) (awayA : ¬InCut P Q a) (ax : a≠x) (ay : a≠y)
    (first : colour a x=green) (last : colour a y=green) :
    Erdos556.MonochromaticCycle (2*m+1) colour := by
  obtain ⟨xPick,_,xEdges⟩ := xType.2.2.2
  obtain ⟨yPick,_,yEdges⟩ := yType.2.2.2
  let z : Fin (m-2) := ⟨0,by omega⟩
  have yP : colour y (P (yPick z))=green := by simpa [other] using yEdges z
  have xQ : colour x (Q (xPick z))=green := by simpa [other] using xEdges z
  obtain ⟨path,inside⟩ := opposite_other_cliques (by omega) colour symmetric green P Q
    pDistinct qDistinct apart cut y x (Ne.symm different) awayY awayX (yPick z) (xPick z) yP xQ
  let G := colourGraph colour symmetric green
  have avoid : ∀ i : Fin 1,∀ k,a≠path.vertex k := by
    intro i k same
    rcases inside k with atY | atX | within
    · exact ay (same.trans atY)
    · exact ax (same.trans atX)
    · exact awayA (same ▸ within)
  have actual := FreshChainClosure.cycle_by_adjoining_fresh_chain G path (by omega)
    (t:=1) (by decide) (fun _ => a) (singleton_injective a) avoid
    ⟨Ne.symm ax,(symmetric x a).trans first⟩ (fun i => Fin.elim0 i) ⟨ay,last⟩
  have length : (2*m-1)+1+1=2*m+1 := by omega
  rw [length] at actual
  obtain ⟨vertices,distinct,edges⟩ := actual
  exact ⟨vertices,distinct,green,fun i => (edges i).2⟩

theorem path_between_same_type {N m : Nat} (four : 4≤m)
    (colour : Erdos556.EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (red green : Fin 3) (P Q : Fin m → Fin N)
    (pDistinct : Function.Injective P) (qDistinct : Function.Injective Q)
    (apart : ∀ i j,P i≠Q j) (cut : ∀ i j,colour (P i) (Q j)=green)
    (x y : Fin N) (different : x≠y)
    (awayX : ¬InCut P Q x) (awayY : ¬InCut P Q y) (side : Bool)
    (xType : ContactType colour red green P Q x side)
    (yType : ContactType colour red green P Q y side) :
    ∃ path : (colourGraph colour symmetric green).SimplePath (2*m-2) x y,
      ∀ i,path.vertex i=x ∨ path.vertex i=y ∨ InCut P Q (path.vertex i) := by
  obtain ⟨xPick,_,xEdges⟩ := xType.2.2.2
  obtain ⟨yPick,yDistinct,yEdges⟩ := yType.2.2.2
  cases side with
  | false =>
    exact same_other_clique four colour symmetric green P Q pDistinct qDistinct apart cut x y different
      awayX awayY xPick yPick yDistinct (by simpa [other] using xEdges) (by simpa [other] using yEdges)
  | true =>
    obtain ⟨path,inside⟩ := same_other_clique four colour symmetric green Q P qDistinct pDistinct
      (fun i j => Ne.symm (apart j i)) (fun i j => (symmetric _ _).trans (cut j i)) x y different
      (fun member => awayX member.symm) (fun member => awayY member.symm)
      xPick yPick yDistinct (by simpa [other] using xEdges) (by simpa [other] using yEdges)
    refine ⟨path,?_⟩
    intro i
    rcases inside i with atX | atY | within
    · exact Or.inl atX
    · exact Or.inr (Or.inl atY)
    · exact Or.inr (Or.inr within.symm)

theorem cycle_from_two_green_anchors_in_same_type {N m : Nat} (four : 4≤m)
    (colour : Erdos556.EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (red green : Fin 3) (P Q : Fin m → Fin N)
    (pDistinct : Function.Injective P) (qDistinct : Function.Injective Q)
    (apart : ∀ i j,P i≠Q j) (cut : ∀ i j,colour (P i) (Q j)=green)
    (x y : Fin N) (different : x≠y)
    (awayX : ¬InCut P Q x) (awayY : ¬InCut P Q y) (side : Bool)
    (xType : ContactType colour red green P Q x side)
    (yType : ContactType colour red green P Q y side)
    (a b : Fin N) (ab : a≠b) (awayA : ¬InCut P Q a) (awayB : ¬InCut P Q b)
    (ax : a≠x) (ay : a≠y) (bx : b≠x) (byy : b≠y)
    (first : colour a x=green) (last : colour b y=green) (middle : colour a b=green) :
    Erdos556.MonochromaticCycle (2*m+1) colour := by
  obtain ⟨path,inside⟩ := path_between_same_type four colour symmetric red green P Q
    pDistinct qDistinct apart cut x y different awayX awayY side xType yType
  let G := colourGraph colour symmetric green
  let chain : Fin 2 → Fin N := fun i => if i.val=0 then b else a
  have chainDistinct : Function.Injective chain := by
    intro i j same
    have ib := i.isLt;have jb := j.isLt
    by_cases iz : i.val=0 <;> by_cases jz : j.val=0
    · exact Fin.ext (by omega)
    · apply False.elim
      apply ab
      dsimp [chain] at same
      rw [if_pos iz,if_neg jz] at same
      exact same.symm
    · apply False.elim
      apply ab
      dsimp [chain] at same
      rw [if_neg iz,if_pos jz] at same
      exact same
    · exact Fin.ext (by omega)
  have avoid : ∀ i k,chain i≠path.vertex k := by
    intro i k same
    have away : ¬InCut P Q (chain i) := by dsimp [chain];split <;> assumption
    have notX : chain i≠x := by dsimp [chain];split <;> assumption
    have notY : chain i≠y := by dsimp [chain];split <;> assumption
    rcases inside k with atX | atY | within
    · exact notX (same.trans atX)
    · exact notY (same.trans atY)
    · exact away (same ▸ within)
  have actual := FreshChainClosure.cycle_by_adjoining_fresh_chain G path (by omega)
    (t:=2) (by decide) chain chainDistinct avoid
    (show G.Adj y (chain 0) by simpa [chain] using (show G.Adj y b from ⟨Ne.symm byy,(symmetric y b).trans last⟩))
    (by intro i;have iz : i.val=0 := by have := i.isLt;omega
        simpa [chain,iz] using (show G.Adj b a from ⟨Ne.symm ab,(symmetric b a).trans middle⟩))
    (show G.Adj (chain (Fin.last 1)) x by simpa [chain] using (show G.Adj a x from ⟨ax,first⟩))
  have length : (2*m-2)+2+1=2*m+1 := by omega
  rw [length] at actual
  obtain ⟨vertices,distinct,edges⟩ := actual
  exact ⟨vertices,distinct,green,fun i => (edges i).2⟩

#check cycle_from_anchor_meeting_both_types
#check cycle_from_two_green_anchors_in_same_type
end Erdos556External.NucleusAnchorRestrictions
