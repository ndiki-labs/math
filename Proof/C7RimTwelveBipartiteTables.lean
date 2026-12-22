module
import all C7RimTwelveBasic

namespace Erdos556External.C7RimTwelveBipartiteTables

open RamseyC9 C7HamiltonianCatalogue C7RimTwelveBasic
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

def finish (m : Fin 2) : Fin 12 := if m=0 then 1 else 3

private def routes (m : Fin 2) : List (Word 13) := if m=0 then
    [[12, 0, 5, 4, 3, 2, 1],
     [12, 0, 11, 4, 3, 2, 1],
     [12, 0, 11, 10, 9, 8, 1],
     [12, 0, 11, 10, 3, 2, 1],
     [12, 0, 11, 10, 9, 2, 1],
     [12, 0, 9, 8, 3, 2, 1],
     [12, 0, 11, 6, 3, 2, 1],
     [12, 0, 11, 10, 9, 4, 1],
     [12, 0, 11, 10, 9, 6, 1]]
    else [[12, 0, 11, 10, 5, 4, 3],
     [12, 0, 11, 10, 9, 4, 3],
     [12, 0, 11, 10, 1, 2, 3],
     [12, 0, 1, 6, 5, 4, 3],
     [12, 0, 11, 10, 9, 8, 3],
     [12, 0, 7, 6, 5, 4, 3],
     [12, 0, 11, 10, 9, 2, 3],
     [12, 0, 1, 2, 5, 4, 3],
     [12, 0, 11, 6, 5, 4, 3]]

def route (m : Fin 2) (i : Fin 9) : Word 13 := (routes m).getD i.val []

private def extras (m : Fin 2) : List (List (Edge 12)) := if m=0 then
    [[(0, 5)],
     [(4, 11)],
     [(1, 8)],
     [(3, 10)],
     [(2, 9)],
     [(0, 9), (3, 8)],
     [(3, 6), (6, 11)],
     [(1, 4), (4, 9)],
     [(1, 6), (6, 9)]]
    else [[(5, 10)],
     [(4, 9)],
     [(1, 10)],
     [(1, 6)],
     [(3, 8)],
     [(0, 7)],
     [(2, 9)],
     [(2, 5)],
     [(6, 11)]]

def extra (m : Fin 2) (i : Fin 9) : List (Edge 12) := (extras m).getD i.val []

def Opposite (p : Edge 12) : Prop := p.1.val%2≠p.2.val%2

instance (p : Edge 12) : Decidable (Opposite p) := by unfold Opposite;infer_instance

theorem allowed : ∀ (m : Fin 2) (i : Fin 9),∀ e∈extra m i,e∈edgePairs 12 ∧ Opposite e := by
  decide +kernel

theorem disjoint : ∀ (m : Fin 2) (i j : Fin 9) (e : Edge 12),
    e∈extra m i → e∈extra m j → i=j := by decide +kernel

theorem complete : ∀ (m : Fin 2) (i : Fin 9),
    Seven (route m i) (outer 0 :: outer (finish m) :: rim12 ++ (extra m i).map cast_pair) :=
  by decide +kernel

theorem direct :
    Seven [12,0,1,2,3,4,5] (outer 0 :: outer 5 :: rim12) := by decide +kernel

end Erdos556External.C7RimTwelveBipartiteTables
