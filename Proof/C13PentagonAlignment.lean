module
import all C13RimExterior
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi

/-! Christian Hissibini, private. A full cut between two vertex-disjoint
pentagons in a triangle-free graph forces a cyclic alignment of the
two-attachment rows. The finite checks are only on labels of a fixed
pentagon. -/
namespace Erdos556External.C13PentagonAlignment

open RamseyC12 C12RimSplice C12RostaFrame C12RostaRed C13ShortestOddRim C13RimExterior
open C12ShortCircumference (relation)
open C13OddRimBudget (triangle_free_of_no_three)
open RamseyC9 (cycleStep)
set_option autoImplicit false
set_option maxRecDepth 16384

def pair (i : Fin 5) : Finset (Fin 5) := {cycleStep i 1,cycleStep i 4}

def consecutive (i j : Fin 5) : Bool :=
  (cycleStep i 1==j) || (cycleStep j 1==i)

private theorem pair_of_stable : ∀ S : Finset (Fin 5),S.card=2 →
    (∀ i∈S,∀ j∈S,consecutive i j=false) → ∃ i,pair i=S := by decide +kernel

private theorem disjoint_pair : ∀ a b : Fin 5,Disjoint (pair a) (pair b) →
    consecutive a b=true := by decide +kernel

theorem direction : ∀ f : Fin 5→Fin 5,(∀ i,consecutive (f i) (f (cycleStep i 1))=true) →
    (∀ i,f i=cycleStep (f 0) i.val) ∨ (∀ i,f i=cycleStep (f 0) (5-i.val)) := by decide +kernel

theorem recruit {n : Nat} (G : Graph n) (r : Rim G 5) (E : Exterior G r) (t : Rim E.graph 5)
    (shorter : MissingShorterOdd G 5)
    (full : ∀ i,(touches r (E.label (t.vertices i))).card=2) :
    ∃ centre : Fin 5→Fin 5,
      (∀ i,pair (centre i)=touches r (E.label (t.vertices i))) ∧
      ((∀ i,centre i=cycleStep (centre 0) i.val) ∨ (∀ i,centre i=cycleStep (centre 0) (5-i.val))) := by
  classical
  let H := relation G
  let contact (i : Fin 5) := touches r (E.label (t.vertices i))
  have triangle := triangle_free_of_no_three G (shorter 3 (by decide) (by decide))
  have avoidTriangle {x y z : Fin n} (xy : H.Adj x y) (yz : H.Adj y z) (zx : H.Adj z x) : False :=
    Bool.false_ne_true ((triangle x y z xy yz).symm.trans zx)
  have noRimEdge (i a b : Fin 5) (ha : a∈contact i) (hb : b∈contact i) :
      consecutive a b=false := by
    apply Bool.eq_false_of_not_eq_true
    intro yes
    have first := (touches_iff r _ _).mp ha
    have second := (touches_iff r _ _).mp hb
    rcases Bool.or_eq_true_iff.mp yes with ab | ba
    · have eq : cycleStep a 1=b := beq_iff_eq.mp ab
      have edge : H.Adj (r.vertices a) (r.vertices b) := eq ▸ r.follows a (cycleStep a 1) rfl
      exact avoidTriangle edge second (H.symmetric first)
    have eq : cycleStep b 1=a := beq_iff_eq.mp ba
    have edge : H.Adj (r.vertices b) (r.vertices a) := eq ▸ r.follows b (cycleStep b 1) rfl
    exact avoidTriangle edge first (H.symmetric second)
  choose centre marks using (fun i=>pair_of_stable (contact i) (full i) (fun a ha b hb=>noRimEdge i a b ha hb))
  have along (i : Fin 5) : consecutive (centre i) (centre (cycleStep i 1))=true := by
    apply disjoint_pair
    rw [marks,marks]
    apply Finset.disjoint_left.mpr
    intro a ha hb
    have first : H.Adj (r.vertices a) (E.label (t.vertices i)) := (touches_iff r _ _).mp ha
    have second : H.Adj (r.vertices a) (E.label (t.vertices (cycleStep i 1))) :=
      (touches_iff r _ _).mp hb
    have consecutiveRim : H.Adj (E.label (t.vertices i)) (E.label (t.vertices (cycleStep i 1))) :=
      t.follows i (cycleStep i 1) rfl
    exact avoidTriangle first consecutiveRim (H.symmetric second)
  exact ⟨centre,marks,direction centre along⟩

set_option pp.fullNames true in
#check @recruit
#print axioms recruit

end Erdos556External.C13PentagonAlignment
