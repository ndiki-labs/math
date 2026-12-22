module
import all Erdos556External.BridgeConcentration

/-! Private #556, Christian Hissibini.
Concentrate both colours on the same supplied partition. The retained
blocks are actual intersections. Their combined loss is at most six,
with both rare cross-codegree bounds on these same remaining witnesses.
Producing the two frames from the recruitment split is upstream.
-/
namespace Erdos556External.TwoColourConcentration

open Erdos556 CommonNeighbourPools BridgeConcentration

theorem filter_card_of_subset {V : Type u} [DecidableEq V] (pool selected : List V)
    (distinct : pool.Nodup) (selectedDistinct : selected.Nodup) (subset : selected ⊆ pool) :
    (pool.filter (fun x => decide (x ∈ selected))).length=selected.length := by
  have filteredDistinct : (pool.filter (fun x => decide (x ∈ selected))).Nodup := distinct.filter _
  have perm : (pool.filter (fun x => decide (x ∈ selected))).Perm selected := by
    apply (List.perm_ext_iff_of_nodup filteredDistinct selectedDistinct).mpr
    intro x
    constructor
    · intro hx
      exact of_decide_eq_true (List.mem_filter.mp hx).2
    · intro hx
      exact List.mem_filter.mpr ⟨subset hx,by simp [hx]⟩
  exact perm.length_eq

theorem intersection_bound {V : Type u} [DecidableEq V] (pool P Q : List V)
    (distinct : pool.Nodup) (pDistinct : P.Nodup) (qDistinct : Q.Nodup)
    (pSubset : P ⊆ pool) (qSubset : Q ⊆ pool) :
    ∃ I : List V,I.Nodup ∧ I ⊆ P ∧ I ⊆ Q ∧ P.length+Q.length ≤ pool.length+I.length := by
  let I := P.filter (fun x => decide (x ∈ Q))
  have iDistinct : I.Nodup := pDistinct.filter _
  have iMember : ∀ x,x ∈ I ↔ x ∈ P ∧ x ∈ Q := by intro x; simp [I]
  have iP : I ⊆ P := fun _ hx => ((iMember _).mp hx).1
  have iQ : I ⊆ Q := fun _ hx => ((iMember _).mp hx).2
  have count := DenseCorePaths.common_count pool
    (fun x => decide (x ∈ P)) (fun x => decide (x ∈ Q))
  have predicate : (fun x => decide (x ∈ P) && decide (x ∈ Q))=(fun x => decide (x ∈ I)) := by
    funext x
    simp [I]
  rw [predicate] at count
  have pCount := filter_card_of_subset pool P distinct pDistinct pSubset
  have qCount := filter_card_of_subset pool Q distinct qDistinct qSubset
  have iCount := filter_card_of_subset pool I distinct iDistinct (List.Subset.trans iP pSubset)
  rw [pCount,qCount,iCount] at count
  exact ⟨I,iDistinct,iP,iQ,count⟩

theorem concentrate_both {N m : Nat} (f g : Frame N m)
    (sameVertices : g.vertices=f.vertices) (sameA : g.A=f.A) (sameB : g.B=f.B)
    (sameColour : g.colour=f.colour)
    (cycleFree : ¬ MonochromaticCycle (2*m+1) f.colour) :
    ∃ P Q : List (Fin N),P.Nodup ∧ Q.Nodup ∧ P ⊆ f.A ∧ Q ⊆ f.B ∧
      f.A.length+f.B.length ≤ P.length+Q.length+6 ∧
      f.A.length ≤ P.length+6 ∧ f.B.length ≤ Q.length+6 ∧
      ∀ x ∈ P,∀ y ∈ Q,(common f.vertices f.colour f.c x y).length ≤ 3 ∧
        (common f.vertices f.colour g.c x y).length ≤ 3 := by
  obtain ⟨P1,Q1,p1Distinct,q1Distinct,p1Subset,q1Subset,budget1,rare1⟩ := concentrate f cycleFree
  have gFree : ¬ MonochromaticCycle (2*m+1) g.colour := by simpa only [sameColour] using cycleFree
  obtain ⟨P2,Q2,p2Distinct,q2Distinct,p2Subset,q2Subset,budget2,rare2⟩ := concentrate g gFree
  rw [sameA] at p2Subset
  rw [sameB] at q2Subset
  rw [sameA,sameB] at budget2
  obtain ⟨P,pDistinct,pIn1,pIn2,pCount⟩ := intersection_bound f.A P1 P2 f.aDistinct
    p1Distinct p2Distinct p1Subset p2Subset
  obtain ⟨Q,qDistinct,qIn1,qIn2,qCount⟩ := intersection_bound f.B Q1 Q2 f.bDistinct
    q1Distinct q2Distinct q1Subset q2Subset
  have p1Size := p1Distinct.length_le_of_subset p1Subset
  have p2Size := p2Distinct.length_le_of_subset p2Subset
  have q1Size := q1Distinct.length_le_of_subset q1Subset
  have q2Size := q2Distinct.length_le_of_subset q2Subset
  refine ⟨P,Q,pDistinct,qDistinct,List.Subset.trans pIn1 p1Subset,List.Subset.trans qIn1 q1Subset,
    by omega,by omega,by omega,?_⟩
  intro x hx y hy
  refine ⟨rare1 x (pIn1 hx) y (qIn1 hy),?_⟩
  have second := rare2 x (pIn2 hx) y (qIn2 hy)
  simpa only [sameVertices,sameColour] using second

#check filter_card_of_subset
#print axioms filter_card_of_subset
#check intersection_bound
#print axioms intersection_bound
#check concentrate_both
#print axioms concentrate_both

end Erdos556External.TwoColourConcentration
