module
import all C13ChordCover
import all RamseyC9.BrandtNine
import all C12RimSplice

/-! Christian Hissibini, private. The only finite search is on
chords of a labelled Hamiltonian fourteen-cycle. All forbidden
single chords and pairs come with a thirteen-vertex cycle. -/
namespace Erdos556External.C13Hamiltonian14Certificate

open RamseyC9 ExteriorBlockReduction C13ChordCover
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

abbrev Edge := Fin 14×Fin 14
abbrev Chord := Fin 63

def ordered (x y : Fin 14) : Edge := if x≤y then (x,y) else (y,x)

def onRim (e : Edge) : Bool :=
  decide (cycleStep e.1 1=e.2 ∨ cycleStep e.2 1=e.1)

def jumpTwo (e : Edge) : Bool :=
  decide (cycleStep e.1 2=e.2 ∨ cycleStep e.2 2=e.1)

structure Witness where
  usingChords : List Chord
  route : Fin 13→Fin 14

def allowedEdge (anchor : Edge) (chord : Chord→Edge) (options : List Chord) (e : Edge) : Bool :=
  onRim e || decide (e=anchor) || options.any (fun i=>decide (e=chord i))

def routeValid (anchor : Edge) (chord : Chord→Edge) (W : Witness) : Bool :=
  decide (∀ i j,W.route i=W.route j → i=j) &&
    decide (∀ i,allowedEdge anchor chord W.usingChords (ordered (W.route i) (W.route (Erdos556.next i))))

def banned (rows : List Witness) (i : Chord) : Bool :=
  rows.any (fun row=>decide (row.usingChords=[i]))

def conflict (rows : List Witness) (i j : Chord) : Bool :=
  rows.any (fun row=>decide (row.usingChords=[i,j] ∨ row.usingChords=[j,i]))

theorem witness (G : Graph 14) (anchor : Edge) (chord : Chord→Edge)
    (rim : ∀ i,G.Adj i (cycleStep i 1)) (anchorColour : G.Adj anchor.1 anchor.2)
    (W : Witness) (valid : routeValid anchor chord W)
    (actual : ∀ i∈W.usingChords,G.Adj (chord i).1 (chord i).2) :
    ContainsExact G 13 := by
  have unroll (x y : Fin 14) : G.Adj (ordered x y).1 (ordered x y).2 → G.Adj x y := by
    intro edge
    by_cases xy : x≤y
    · simpa [ordered,xy] using edge
    exact G.symmetric (by simpa [ordered,xy] using edge)
  have graphEdge (e : Edge) (member : allowedEdge anchor chord W.usingChords e) : G.Adj e.1 e.2 := by
    simp only [allowedEdge,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true] at member
    rcases member with (here|same)|⟨i,hi,eq⟩
    · have inside := of_decide_eq_true here
      rcases inside with e1|e2
      · rw [←e1]
        exact rim _
      rw [←e2]
      exact G.symmetric (rim _)
    · exact same.symm ▸ anchorColour
    exact eq.symm ▸ actual i hi
  have full : decide (∀ i j,W.route i=W.route j → i=j)=true ∧
      decide (∀ i,allowedEdge anchor chord W.usingChords (ordered (W.route i) (W.route (Erdos556.next i))))=true := by
    simpa only [routeValid,Bool.and_eq_true] using valid
  have observed := of_decide_eq_true full.2
  have once : ∀ i j,W.route i=W.route j → i=j := of_decide_eq_true full.1
  exact ⟨W.route,once,fun i=>unroll _ _ (graphEdge _ (observed i))⟩

theorem rules_out (G : Graph 14) (anchor : Edge) (chord : Chord→Edge)
    (rim : ∀ i,G.Adj i (cycleStep i 1)) (anchorColour : G.Adj anchor.1 anchor.2)
    (absent : ¬ContainsExact G 13) (rows : List Witness)
    (checkedRows : rows.all (routeValid anchor chord)) :
    (∀ i,banned rows i → ¬G.Adj (chord i).1 (chord i).2) ∧
    (∀ i j,G.Adj (chord i).1 (chord i).2 → G.Adj (chord j).1 (chord j).2 → conflict rows i j=false) := by
  have valid : ∀ W∈rows,routeValid anchor chord W := List.all_eq_true.mp checkedRows
  refine ⟨?_,?_⟩
  · intro i bad edge
    obtain ⟨W,mem,using_⟩ := List.any_eq_true.mp bad
    have eq : W.usingChords=[i] := of_decide_eq_true using_
    exact absent (witness G anchor chord rim anchorColour W (valid W mem) (by
      intro j hj
      rw [eq] at hj
      exact (List.mem_singleton.mp hj).symm ▸ edge))
  intro i j left right
  by_contra match_
  obtain ⟨W,mem,using_⟩ := List.any_eq_true.mp (Bool.eq_true_of_ne_false match_)
  apply absent (witness G anchor chord rim anchorColour W (valid W mem) ?_)
  intro k hk
  rcases of_decide_eq_true using_ with eq|eq
  · rw [eq] at hk
    rcases List.mem_cons.mp hk with rfl|last
    · exact left
    exact (List.mem_singleton.mp last).symm ▸ right
  rw [eq] at hk
  rcases List.mem_cons.mp hk with rfl|last
  · exact right
  exact (List.mem_singleton.mp last).symm ▸ left

#print axioms rules_out
end Erdos556External.C13Hamiltonian14Certificate
