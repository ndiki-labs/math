module
import all C13Order41ContactPaid

/-! Christian Hissibini, private. A marked exterior row at the two
longer returns has at most three positions. Both end anchors and
a forbidden eleven-edge segment use the same actual return. -/
namespace Erdos556External.C13Order42ThinSlots

open RamseyC12 C12CliqueExteriorPaths C13CliqueRestrictedEar C13PathsOnDisjointSets
open C13ColourSmallCliqueReturns (Triangular)
open C13SmallCliquePhysicalCut (exterior marked)
open C13SmallCliqueMarkedBlocks (clique threshold)
open C13SmallCliqueEarGeometry (slots witnessed separated)
open C12ShortCircumference (relation)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 16384

private theorem no_eleven {n : Nat} {G : Graph n} (T : Triangular G) (avoid : ¬G.ContainsCycle 13)
    {z : Fin n} (out : z∈exterior T) {i j : Nat} (hi : i∈slots T.route z) (hj : j∈slots T.route z)
    (gap : j=i+11) : False := by
  obtain ⟨i,ei,first⟩ := (witnessed T.route z _).mp hi
  obtain ⟨j,ej,last⟩ := (witnessed T.route z _).mp hj
  let P := T.route.route.path
  let segmentPath := segment P i j (by omega)
  let point : On (relation G) 0 z z ({z} : Set (Fin n)) :=
    ⟨RamseyC9.Graph.SimplePath.single (relation G) z,fun _=>rfl⟩
  have apart : Disjoint (Interval P i j) ({z} : Set (Fin n)) := by
    apply Set.disjoint_singleton_right.mpr
    rintro ⟨v,_,_,rfl⟩
    exact (earOld% C13SmallCliqueCoreDebits Erdos556External.C13SmallCliqueCoreDebits.off_path) out ⟨v,rfl⟩
  let W := connect segmentPath point apart ((G.symm _ _).trans last)
  have cycle := closes G W first
  have eq : j.val-i.val+1+0+1=13 := by omega
  exact avoid (eq ▸ cycle)

theorem paid {n : Nat} {G : Graph n} (T : Triangular G) (avoid : ¬G.ContainsCycle 13)
    {z : Fin n} (hit : z∈marked T)
    (caseWidth : (T.a=1 ∧ T.route.length=12) ∨ (T.a=2 ∧ T.route.length=13)) :
    (slots T.route z).card≤3 := by
  classical
  let S := slots T.route z
  have out := (Finset.mem_filter.mp hit).1
  have awayK := (earOld% C13SmallCliqueCoreDebits Erdos556External.C13SmallCliqueCoreDebits.out_clique) out
  have awayP := (earOld% C13SmallCliqueCoreDebits Erdos556External.C13SmallCliqueCoreDebits.off_path) out
  have leftRight (q : Nat) (hq : q∈S) : q≤T.route.length ∧
      ¬(threshold T.a≤q+1 ∧ q+1<T.route.length) ∧
      ¬(threshold T.a≤T.route.length-q+1 ∧ T.route.length-q+1<T.route.length) := by
    obtain ⟨i,rfl,adj⟩ := (witnessed T.route z q).mp hq
    obtain ⟨l,lne,lc⟩ := (earOld% C13SmallCliqueCoreDebits Erdos556External.C13SmallCliqueCoreDebits.anchors)
      T hit T.route.route.a
    obtain ⟨r,rne,rc⟩ := (earOld% C13SmallCliqueCoreDebits Erdos556External.C13SmallCliqueCoreDebits.anchors)
      T hit T.route.route.b
    exact ⟨Nat.le_of_lt_succ i.isLt,
      ((earOld% C13SmallCliqueRowBounds Erdos556External.C13SmallCliqueRowBounds.sides) T out adj lc).1 lne,
      ((earOld% C13SmallCliqueRowBounds Erdos556External.C13SmallCliqueRowBounds.sides) T out adj rc).2 rne⟩
  rcases caseWidth with ⟨type,length⟩|⟨type,length⟩
  · have limit : threshold T.a=8 := by rw [type];decide
    have possible (q : Nat) (hq : q∈S) : q=0 ∨ q=1 ∨ q=6 ∨ q=11 ∨ q=12 := by
      have bound := leftRight q hq
      omega
    by_cases middle : 6∈S
    · have small : S⊆{6} := by
        intro j hj
        rcases possible j hj with rfl|rfl|rfl|rfl|rfl
        · have pay := separated T.route awayK awayP hj middle (by decide)
          omega
        · have pay := separated T.route awayK awayP hj middle (by decide)
          omega
        · exact Finset.mem_singleton_self _
        · have pay := separated T.route awayK awayP middle hj (by decide)
          omega
        · have pay := separated T.route awayK awayP middle hj (by decide)
          omega
      exact (Finset.card_le_card small).trans (by decide)
    by_cases first : 0∈S
    · have denied : 11∉S := fun h=>no_eleven T avoid out first h (by decide)
      have sub : S⊆{0,1,12} := by
        intro j hj
        rcases possible j hj with rfl|rfl|rfl|rfl|rfl
        · decide
        · decide
        · exact (middle hj).elim
        · exact (denied hj).elim
        decide
      exact (Finset.card_le_card sub).trans (by decide)
    have sub : S⊆{1,11,12} := by
      intro j hj
      rcases possible j hj with rfl|rfl|rfl|rfl|rfl
      · exact (first hj).elim
      · decide
      · exact (middle hj).elim
      · decide
      decide
    exact (Finset.card_le_card sub).trans (by decide)
  have limit : threshold T.a=7 := by rw [type];decide
  have possible (q : Nat) (hq : q∈S) : q=0 ∨ q=1 ∨ q=12 ∨ q=13 := by
    have bound := leftRight q hq
    omega
  by_cases first : 1∈S
  · have denied : 12∉S := fun h=>no_eleven T avoid out first h (by decide)
    have sub : S⊆{0,1,13} := by
      intro j hj
      rcases possible j hj with rfl|rfl|rfl|rfl
      · decide
      · decide
      · exact (denied hj).elim
      decide
    exact (Finset.card_le_card sub).trans (by decide)
  have sub : S⊆{0,12,13} := by
    intro j hj
    rcases possible j hj with rfl|rfl|rfl|rfl
    · decide
    · exact (first hj).elim
    · decide
    decide
  exact (Finset.card_le_card sub).trans (by decide)

#print axioms paid
end Erdos556External.C13Order42ThinSlots

