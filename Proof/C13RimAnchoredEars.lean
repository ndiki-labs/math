module
import all C13HeptagonTwoEars
import all C13TwoPentagonEars

/-! Christian Hissibini, private. Actual rim arcs give ears with the
prescribed endpoints. An adjacent pair of exterior vertices then forbids
simultaneous anchors at distance zero or two on a shortest heptagon. -/
namespace Erdos556External.C13RimAnchoredEars

open RamseyC12 C12RostaFrame C12RostaRed C12RimSplice C13ShortestOddRim
open C12ShortCircumference (relation)
open RamseyC9 (cycleStep)
set_option autoImplicit false
set_option maxRecDepth 16384

private theorem arc {n k l : Nat} (G : Graph n) (S : Rim G k) (fit : l<k) (a : Fin k) :
    ∃ P : (relation G).SimplePath l (S.vertices a) (S.vertices (cycleStep a l)),
      ∀ i,P.vertex i∈Set.range S.vertices := by
  have actual (j : Fin k) : (relation G).Adj (S.vertices j) (S.vertices (cycleStep j 1)) := S.follows _ _ rfl
  refine ⟨(relation G).path_along_cycle S.vertices S.vertices.injective actual a fit,?_⟩
  intro i
  exact ⟨cycleStep a i.val,rfl⟩

theorem direction {n k l : Nat} (G : Graph n) (S : Rim G k) (fit : l<k) {a b : Fin k}
    (orientation : cycleStep a l=b ∨ cycleStep b l=a) :
    ∃ P : (relation G).SimplePath l (S.vertices a) (S.vertices b),
      ∀ i,P.vertex i∈Set.range S.vertices := by
  rcases orientation with forward|backward
  · rw [←forward]
    exact arc G S fit a
  obtain ⟨P,inside⟩ := arc G S fit b
  have here (i : Fin (l+1)) : P.reverse.vertex i∈Set.range S.vertices := by
    simpa only [RamseyC9.Graph.SimplePath.reverse] using inside i.rev
  rw [←backward]
  exact ⟨P.reverse,here⟩

theorem on_heptagon {n k w : Nat} (G : Graph n) (R : Rim G 7) (S : Rim G k)
    (fit : w<k) (i : Fin 7) {a b : Fin k}
    (first : a∈touches S (R.vertices i)) (last : b∈touches S (R.vertices (cycleStep i 1)))
    (turn : cycleStep a w=b ∨ cycleStep b w=a) :
    ∃ E : C13HeptagonTwoEars.Ear R i w,Set.range E.inside⊆Set.range S.vertices := by
  obtain ⟨P,fresh⟩ := direction G S fit turn
  let E : C13HeptagonTwoEars.Ear R i w :=
    { inside := ⟨P.vertex,P.injective⟩
      starts := by
        change (relation G).Adj (R.vertices i) (P.vertex ⟨0,by omega⟩)
        rw [P.first]
        exact (relation G).symmetric ((touches_iff S _ _).mp first)
      follows := P.consecutive
      finishes := by
        change (relation G).Adj (P.vertex (Fin.last w)) (R.vertices (cycleStep i 1))
        rw [P.last]
        exact (touches_iff S _ _).mp last }
  exact ⟨E,fun _ ⟨j,equal⟩=>equal ▸ fresh j⟩

theorem on_pentagon {n k : Nat} (G : Graph n) (R : Rim G 5) (S : Rim G k)
    (fit : 3<k) (i : Fin 5) {a b : Fin k}
    (first : a∈touches S (R.vertices i)) (last : b∈touches S (R.vertices (cycleStep i 1)))
    (turn : cycleStep a 3=b ∨ cycleStep b 3=a) :
    ∃ E : C13TwoPentagonEars.Ear R i,Set.range E.inside⊆Set.range S.vertices := by
  obtain ⟨P,fresh⟩ := direction G S fit turn
  let E : C13TwoPentagonEars.Ear R i :=
    { inside := ⟨P.vertex,P.injective⟩
      starts := by
        change (relation G).Adj (R.vertices i) (P.vertex ⟨0,by omega⟩)
        rw [P.first]
        exact (relation G).symmetric ((touches_iff S _ _).mp first)
      follows := P.consecutive
      finishes := by
        change (relation G).Adj (P.vertex (Fin.last 3)) (R.vertices (cycleStep i 1))
        rw [P.last]
        exact (touches_iff S _ _).mp last }
  exact ⟨E,fun _ ⟨j,equal⟩=>equal ▸ fresh j⟩

theorem closes_over_edge {n k l : Nat} (G : Graph n) (S : Rim G k) (fit : l<k)
    {x y : Fin n} (firstFresh : outside S x) (lastFresh : outside S y)
    (edge : (relation G).Adj x y) {a b : Fin k}
    (first : a∈touches S x) (last : b∈touches S y)
    (turn : cycleStep a l=b ∨ cycleStep b l=a) : G.ContainsCycle (l+3) := by
  let H := relation G
  obtain ⟨P,inside⟩ := direction G S fit turn
  let Q := P.snoc y (fun i eq=>by obtain ⟨j,hj⟩ := inside i;exact lastFresh j (hj.trans eq))
    ((touches_iff S _ _).mp last)
  have xFresh (i : Fin (l+1+1)) : Q.vertex i≠x := by
    induction i using Fin.lastCases with
    | last =>
      rw [Q.last]
      intro equal
      exact H.loopless y (equal ▸ edge)
    | cast i =>
      intro equal
      have h : P.vertex i=x := by simpa [Q,RamseyC9.Graph.SimplePath.snoc] using equal
      obtain ⟨j,hj⟩ := inside i
      exact firstFresh j (hj.trans h)
  let complete := Q.snoc x xFresh (H.symmetric edge)
  have close : H.Adj x (S.vertices a) := H.symmetric ((touches_iff S _ _).mp first)
  exact (exact_iff G).mp ⟨complete.vertex,complete.injective,H.cycle_embedding_of_closed_path complete close⟩

#print axioms on_heptagon
#print axioms on_pentagon
#print axioms closes_over_edge
end Erdos556External.C13RimAnchoredEars
