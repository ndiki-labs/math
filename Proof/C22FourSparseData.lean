module
import all Odd34FourFanData
import all Odd35StockSets

namespace Erdos556External.C22FourSparseData
open Odd35LocalRoute Odd35LowData
open Odd34FourFanData (Model Shape graph)
open scoped BigOperators
set_option autoImplicit false

structure Rule where
  need : List (Fin 7×Fin 7)
  rows : List (Fin 7)
  carrier : List (Fin 7)
  witnesses : List ((Fin 7×Fin 7)×List (Option (Fin 7)))

def Rule.atRow (R : Rule) (i : Fin 5) : Fin 7 := atIndex 0 R.rows i.val

def Rule.allowed (R : Rule) (i j : Fin 7) : Bool :=
  R.need.any fun p=>sameEdge i j p.1 p.2

def Rule.gain (R : Rule) (x y : Fin 7) : Option (Fin 7)→Option (Fin 7)→Prop
  | some i,some j => R.allowed i j=true
  | some i,none | none,some i => i=x ∨ i=y
  | none,none => False

instance (R : Rule) (x y : Fin 7) (i j : Option (Fin 7)) : Decidable (R.gain x y i j) := by
  cases i <;> cases j <;> unfold Rule.gain <;> infer_instance

def Rule.route (R : Rule) (i j : Fin 7) : List (Option (Fin 7)) :=
  (R.witnesses.find? (fun e=>sameEdge i j e.1.1 e.1.2)).elim [] Prod.snd

def Verified (R : Rule) : Prop :=
  R.rows.length=5 ∧ R.rows.Nodup ∧
  (∀ i : Fin 4,(R.carrier.contains (R.atRow (i.castAdd 1)))=true) ∧
  Chain 0 R.carrier (fun i j=>R.allowed i j=true) ∧
  (∀ i j : Fin 5,i≠j → Detour (q:=4) (some (0:Fin 7)) (some 4)
    (R.route (R.atRow i) (R.atRow j)) (R.gain (R.atRow i) (R.atRow j)))

instance (R : Rule) : Decidable (Verified R) := by unfold Verified; infer_instance

def costQ (M : Model) (R : Rule) : Nat :=
  ∑ i : Fin 5,Fintype.card {j : Fin 5 // graph M (R.atRow i) (Fin.castAdd 2 j)=true}

def costTag (M : Model) (R : Rule) (j : Fin 2) : Nat :=
  Fintype.card {i : Fin 5 // graph M (R.atRow i) (Fin.natAdd 5 j)=true}

def shift (length : Nat) : Nat :=
  (([7,8,8,9,10,11,12,12] : List Nat)[length % 8]?).getD 0

theorem shift_le (p length : Nat) (lo : 16≤p) (hi : p≤19) (small : length≤7) :
    length+(p+2)/2≤shift length+(p+length)/5 := by
  have audit : ∀ (p : Fin 20) (l : Fin 8), 16≤p.val →
      l.val+(p.val+2)/2≤shift l.val+(p.val+l.val)/5 := by decide +kernel
  exact audit ⟨p,by omega⟩ ⟨length,by omega⟩ lo

def Fits (M : Model) (R : Rule) : Prop :=
  (R.need.all fun e=>graph M e.1 e.2)=true ∧ R.carrier.length≤7 ∧
  (shift R.carrier.length+costQ M R+(∑ j : Fin 2,costTag M R j)<28 ∨
    (R.carrier.contains (R.atRow 4))=true ∧ R.carrier.length+costQ M R+(∑ j : Fin 2,costTag M R j)<28)

instance (M : Model) (R : Rule) : Decidable (Fits M R) := by unfold Fits; infer_instance
private def directCatalog : List (List (Fin 7)) := [[0, 1, 2, 5, 6, 4], [0, 6, 2, 1, 3, 4], [0, 1, 3, 2, 5, 4], [0, 5, 6, 2, 3, 4], [0, 1, 5, 3, 2, 4], [0, 3, 2, 1, 5, 4], [0, 5, 3, 2, 1, 4], [0, 1, 5, 6, 3, 4], [0, 2, 1, 5, 3, 4], [0, 2, 1, 5, 6, 4], [0, 5, 3, 1, 2, 4], [0, 2, 3, 1, 5, 4], [0, 5, 6, 3, 2, 4]]
set_option maxHeartbeats 0 in
private def paidCatalog : List Rule := [
  ⟨[(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (1,2), (1,4), (2,3), (2,4), (2,5), (2,6), (3,4), (4,6)],[1, 3, 4, 6, 5],[1, 0, 3, 4, 6],[((1,3),[some 0, some 1, none, some 3, some 2, some 4]), ((1,4),[some 0, some 3, some 2, some 1, none, some 4]), ((1,5),[some 0, some 1, none, some 5, some 2, some 3, some 4]), ((1,6),[some 0, some 1, none, some 6, some 2, some 3, some 4]), ((3,4),[some 0, some 1, some 2, some 3, none, some 4]), ((3,5),[some 0, some 1, some 2, some 5, none, some 3, some 4]), ((3,6),[some 0, some 1, some 2, some 3, none, some 6, some 4]), ((4,5),[some 0, some 1, some 2, some 5, none, some 4]), ((4,6),[some 0, some 1, some 2, some 6, none, some 4]), ((5,6),[some 0, some 1, some 2, some 5, none, some 6, some 4])]⟩,
  ⟨[(0,1), (0,2), (0,3), (0,4), (0,6), (1,2), (1,4), (2,3), (2,5), (2,6), (3,4), (4,5), (4,6)],[0, 1, 3, 5, 6],[1, 0, 3, 2, 5],[((0,1),[some 0, none, some 1, some 2, some 3, some 4]), ((0,3),[some 0, none, some 3, some 2, some 1, some 4]), ((0,5),[some 0, none, some 5, some 2, some 1, some 4]), ((0,6),[some 0, none, some 6, some 2, some 1, some 4]), ((1,3),[some 0, some 1, none, some 3, some 2, some 5, some 4]), ((1,5),[some 0, some 1, none, some 5, some 2, some 3, some 4]), ((1,6),[some 0, some 1, none, some 6, some 2, some 3, some 4]), ((3,5),[some 0, some 1, some 2, some 3, none, some 5, some 4]), ((3,6),[some 0, some 1, some 2, some 3, none, some 6, some 4]), ((5,6),[some 0, some 1, some 2, some 5, none, some 6, some 4])]⟩,
  ⟨[(0,1), (0,2), (0,3), (0,4), (0,6), (1,2), (1,4), (2,3), (2,4), (2,5), (2,6), (3,4), (4,5), (4,6)],[0, 1, 3, 5, 6],[1, 0, 3, 2, 5],[((0,1),[some 0, none, some 1, some 2, some 3, some 4]), ((0,3),[some 0, none, some 3, some 2, some 1, some 4]), ((0,5),[some 0, none, some 5, some 2, some 1, some 4]), ((0,6),[some 0, none, some 6, some 2, some 1, some 4]), ((1,3),[some 0, some 1, none, some 3, some 2, some 4]), ((1,5),[some 0, some 1, none, some 5, some 2, some 3, some 4]), ((1,6),[some 0, some 1, none, some 6, some 2, some 3, some 4]), ((3,5),[some 0, some 1, some 2, some 3, none, some 5, some 4]), ((3,6),[some 0, some 1, some 2, some 3, none, some 6, some 4]), ((5,6),[some 0, some 1, some 2, some 5, none, some 6, some 4])]⟩,
  ⟨[(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (1,2), (1,4), (2,3), (2,4), (2,5), (2,6), (3,4), (4,5)],[1, 3, 4, 5, 6],[1, 0, 3, 4, 5],[((1,3),[some 0, some 1, none, some 3, some 2, some 4]), ((1,4),[some 0, some 3, some 2, some 1, none, some 4]), ((1,5),[some 0, some 1, none, some 5, some 2, some 3, some 4]), ((1,6),[some 0, some 1, none, some 6, some 2, some 3, some 4]), ((3,4),[some 0, some 1, some 2, some 3, none, some 4]), ((3,5),[some 0, some 1, some 2, some 3, none, some 5, some 4]), ((3,6),[some 0, some 1, some 2, some 6, none, some 3, some 4]), ((4,5),[some 0, some 1, some 2, some 5, none, some 4]), ((4,6),[some 0, some 1, some 2, some 6, none, some 4]), ((5,6),[some 0, some 1, some 2, some 6, none, some 5, some 4])]⟩,
  ⟨[(0,1), (0,2), (0,3), (0,4), (0,5), (1,2), (1,4), (2,3), (2,5), (2,6), (3,4), (4,5), (4,6)],[0, 1, 3, 5, 6],[1, 0, 3, 2, 5],[((0,1),[some 0, none, some 1, some 2, some 3, some 4]), ((0,3),[some 0, none, some 3, some 2, some 1, some 4]), ((0,5),[some 0, none, some 5, some 2, some 1, some 4]), ((0,6),[some 0, none, some 6, some 2, some 1, some 4]), ((1,3),[some 0, some 1, none, some 3, some 2, some 5, some 4]), ((1,5),[some 0, some 1, none, some 5, some 2, some 3, some 4]), ((1,6),[some 0, some 1, none, some 6, some 2, some 3, some 4]), ((3,5),[some 0, some 1, some 2, some 3, none, some 5, some 4]), ((3,6),[some 0, some 1, some 2, some 3, none, some 6, some 4]), ((5,6),[some 0, some 1, some 2, some 5, none, some 6, some 4])]⟩,
  ⟨[(0,1), (0,2), (0,3), (0,4), (0,5), (1,2), (1,4), (2,3), (2,4), (2,5), (2,6), (3,4), (4,5), (4,6)],[0, 1, 3, 5, 6],[1, 0, 3, 2, 5],[((0,1),[some 0, none, some 1, some 2, some 3, some 4]), ((0,3),[some 0, none, some 3, some 2, some 1, some 4]), ((0,5),[some 0, none, some 5, some 2, some 1, some 4]), ((0,6),[some 0, none, some 6, some 2, some 1, some 4]), ((1,3),[some 0, some 1, none, some 3, some 2, some 4]), ((1,5),[some 0, some 1, none, some 5, some 2, some 3, some 4]), ((1,6),[some 0, some 1, none, some 6, some 2, some 3, some 4]), ((3,5),[some 0, some 1, some 2, some 3, none, some 5, some 4]), ((3,6),[some 0, some 1, some 2, some 3, none, some 6, some 4]), ((5,6),[some 0, some 1, some 2, some 5, none, some 6, some 4])]⟩,
  ⟨[(0,1), (0,2), (0,3), (0,5), (0,6), (1,2), (1,4), (2,3), (2,5), (2,6), (3,4), (4,5), (4,6)],[1, 3, 4, 5, 6],[1, 0, 3, 4, 5],[((1,3),[some 0, some 1, none, some 3, some 2, some 5, some 4]), ((1,4),[some 0, some 3, some 2, some 1, none, some 4]), ((1,5),[some 0, some 1, none, some 5, some 2, some 3, some 4]), ((1,6),[some 0, some 1, none, some 6, some 2, some 3, some 4]), ((3,4),[some 0, some 1, some 2, some 3, none, some 4]), ((3,5),[some 0, some 1, some 2, some 3, none, some 5, some 4]), ((3,6),[some 0, some 1, some 2, some 3, none, some 6, some 4]), ((4,5),[some 0, some 1, some 2, some 5, none, some 4]), ((4,6),[some 0, some 1, some 2, some 6, none, some 4]), ((5,6),[some 0, some 1, some 2, some 5, none, some 6, some 4])]⟩,
  ⟨[(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (1,2), (1,4), (2,3), (2,5), (2,6), (3,4), (4,5), (4,6)],[1, 2, 3, 5, 6],[1, 0, 3, 2, 5, 4, 6],[((1,2),[some 0, some 1, none, some 2, some 3, some 4]), ((1,3),[some 0, some 1, none, some 3, some 2, some 5, some 4]), ((1,5),[some 0, some 1, none, some 5, some 2, some 3, some 4]), ((1,6),[some 0, some 1, none, some 6, some 2, some 3, some 4]), ((2,3),[some 0, some 1, some 2, none, some 3, some 4]), ((2,5),[some 0, some 1, some 2, none, some 5, some 4]), ((2,6),[some 0, some 1, some 2, none, some 6, some 4]), ((3,5),[some 0, some 1, some 2, some 3, none, some 5, some 4]), ((3,6),[some 0, some 1, some 2, some 3, none, some 6, some 4]), ((5,6),[some 0, some 1, some 2, some 5, none, some 6, some 4])]⟩,
  ⟨[(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (1,2), (2,3), (2,4), (2,5), (2,6), (3,4), (4,5), (4,6)],[1, 3, 4, 5, 6],[1, 0, 3, 4, 5],[((1,3),[some 0, some 1, none, some 3, some 2, some 4]), ((1,4),[some 0, some 3, some 2, some 1, none, some 4]), ((1,5),[some 0, some 1, none, some 5, some 2, some 3, some 4]), ((1,6),[some 0, some 1, none, some 6, some 2, some 3, some 4]), ((3,4),[some 0, some 1, some 2, some 3, none, some 4]), ((3,5),[some 0, some 1, some 2, some 3, none, some 5, some 4]), ((3,6),[some 0, some 1, some 2, some 3, none, some 6, some 4]), ((4,5),[some 0, some 1, some 2, some 5, none, some 4]), ((4,6),[some 0, some 1, some 2, some 6, none, some 4]), ((5,6),[some 0, some 1, some 2, some 5, none, some 6, some 4])]⟩,
  ⟨[(0,1), (0,3), (0,5), (0,6), (1,2), (1,4), (2,3), (2,4), (2,5), (2,6), (3,4), (4,5), (4,6)],[0, 1, 3, 5, 6],[1, 0, 3, 2, 5],[((0,1),[some 0, none, some 1, some 2, some 3, some 4]), ((0,3),[some 0, none, some 3, some 2, some 1, some 4]), ((0,5),[some 0, none, some 5, some 2, some 1, some 4]), ((0,6),[some 0, none, some 6, some 2, some 1, some 4]), ((1,3),[some 0, some 1, none, some 3, some 2, some 4]), ((1,5),[some 0, some 1, none, some 5, some 2, some 3, some 4]), ((1,6),[some 0, some 1, none, some 6, some 2, some 3, some 4]), ((3,5),[some 0, some 1, some 2, some 3, none, some 5, some 4]), ((3,6),[some 0, some 1, some 2, some 3, none, some 6, some 4]), ((5,6),[some 0, some 1, some 2, some 5, none, some 6, some 4])]⟩,
  ⟨[(0,1), (0,2), (0,3), (0,5), (0,6), (1,2), (1,4), (2,3), (2,4), (2,5), (2,6), (3,4), (4,5), (4,6)],[0, 1, 3, 5, 6],[1, 0, 3, 2, 5, 4, 6],[((0,1),[some 0, none, some 1, some 2, some 3, some 4]), ((0,3),[some 0, none, some 3, some 2, some 1, some 4]), ((0,5),[some 0, none, some 5, some 2, some 1, some 4]), ((0,6),[some 0, none, some 6, some 2, some 1, some 4]), ((1,3),[some 0, some 1, none, some 3, some 2, some 4]), ((1,5),[some 0, some 1, none, some 5, some 2, some 3, some 4]), ((1,6),[some 0, some 1, none, some 6, some 2, some 3, some 4]), ((3,5),[some 0, some 1, some 2, some 3, none, some 5, some 4]), ((3,6),[some 0, some 1, some 2, some 3, none, some 6, some 4]), ((5,6),[some 0, some 1, some 2, some 5, none, some 6, some 4])]⟩,
  ⟨[(0,1), (0,2), (0,4), (0,5), (0,6), (1,2), (1,4), (2,3), (2,4), (2,5), (2,6), (3,4), (4,5), (4,6)],[0, 1, 3, 5, 6],[1, 0, 5, 2, 3],[((0,1),[some 0, none, some 1, some 2, some 3, some 4]), ((0,3),[some 0, none, some 3, some 2, some 1, some 4]), ((0,5),[some 0, none, some 5, some 2, some 1, some 4]), ((0,6),[some 0, none, some 6, some 2, some 1, some 4]), ((1,3),[some 0, some 1, none, some 3, some 2, some 4]), ((1,5),[some 0, some 1, none, some 5, some 2, some 3, some 4]), ((1,6),[some 0, some 1, none, some 6, some 2, some 3, some 4]), ((3,5),[some 0, some 1, some 2, some 3, none, some 5, some 4]), ((3,6),[some 0, some 1, some 2, some 3, none, some 6, some 4]), ((5,6),[some 0, some 1, some 2, some 5, none, some 6, some 4])]⟩,
  ⟨[(0,1), (0,3), (0,4), (0,5), (0,6), (1,2), (1,4), (2,3), (2,4), (2,5), (2,6), (3,4), (4,5), (4,6)],[0, 1, 3, 5, 6],[1, 0, 3, 2, 5, 4, 6],[((0,1),[some 0, none, some 1, some 2, some 3, some 4]), ((0,3),[some 0, none, some 3, some 2, some 1, some 4]), ((0,5),[some 0, none, some 5, some 2, some 1, some 4]), ((0,6),[some 0, none, some 6, some 2, some 1, some 4]), ((1,3),[some 0, some 1, none, some 3, some 2, some 4]), ((1,5),[some 0, some 1, none, some 5, some 2, some 3, some 4]), ((1,6),[some 0, some 1, none, some 6, some 2, some 3, some 4]), ((3,5),[some 0, some 1, some 2, some 3, none, some 5, some 4]), ((3,6),[some 0, some 1, some 2, some 3, none, some 6, some 4]), ((5,6),[some 0, some 1, some 2, some 5, none, some 6, some 4])]⟩,
  ⟨[(0,1), (0,2), (0,3), (0,5), (0,6), (1,2), (1,4), (2,3), (2,4), (2,5), (2,6), (3,4), (4,5), (4,6)],[0, 1, 3, 5, 6],[1, 0, 3, 2, 5],[((0,1),[some 0, none, some 1, some 2, some 3, some 4]), ((0,3),[some 0, none, some 3, some 2, some 1, some 4]), ((0,5),[some 0, none, some 5, some 2, some 1, some 4]), ((0,6),[some 0, none, some 6, some 2, some 1, some 4]), ((1,3),[some 0, some 1, none, some 3, some 2, some 4]), ((1,5),[some 0, some 1, none, some 5, some 2, some 3, some 4]), ((1,6),[some 0, some 1, none, some 6, some 2, some 3, some 4]), ((3,5),[some 0, some 1, some 2, some 3, none, some 5, some 4]), ((3,6),[some 0, some 1, some 2, some 3, none, some 6, some 4]), ((5,6),[some 0, some 1, some 2, some 5, none, some 6, some 4])]⟩,
  ⟨[(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (1,2), (1,4), (2,3), (2,4), (2,5), (2,6), (3,4), (4,5), (4,6)],[0, 1, 3, 5, 6],[1, 0, 3, 2, 5, 4, 6],[((0,1),[some 0, none, some 1, some 2, some 3, some 4]), ((0,3),[some 0, none, some 3, some 2, some 1, some 4]), ((0,5),[some 0, none, some 5, some 2, some 1, some 4]), ((0,6),[some 0, none, some 6, some 2, some 1, some 4]), ((1,3),[some 0, some 1, none, some 3, some 2, some 4]), ((1,5),[some 0, some 1, none, some 5, some 2, some 3, some 4]), ((1,6),[some 0, some 1, none, some 6, some 2, some 3, some 4]), ((3,5),[some 0, some 1, some 2, some 3, none, some 5, some 4]), ((3,6),[some 0, some 1, some 2, some 3, none, some 6, some 4]), ((5,6),[some 0, some 1, some 2, some 5, none, some 6, some 4])]⟩,
  ⟨[(0, 1), (0, 5), (0, 6), (1, 2), (2, 3), (2, 5), (2, 6), (3, 4)],[3, 4, 5, 6, 1],[4, 3, 2, 5, 0, 6],[((1,3),[some 0,some 5,some 2,some 1,none,some 3,some 4]),((1,4),[some 0,some 5,some 2,some 1,none,some 4]),((1,5),[some 0,some 5,none,some 1,some 2,some 3,some 4]),((1,6),[some 0,some 6,none,some 1,some 2,some 3,some 4]),((3,4),[some 0,some 5,some 2,some 3,none,some 4]),((3,5),[some 0,some 1,some 2,some 5,none,some 3,some 4]),((3,6),[some 0,some 1,some 2,some 6,none,some 3,some 4]),((4,5),[some 0,some 1,some 2,some 5,none,some 4]),((4,6),[some 0,some 1,some 2,some 6,none,some 4]),((5,6),[some 0,some 5,none,some 6,some 2,some 3,some 4])]⟩,
  ⟨[(0, 1), (1, 2), (2, 3), (2, 5), (2, 6), (3, 4), (4, 5), (4, 6)],[0, 1, 5, 6, 3],[0, 1, 2, 5, 4, 6],[((0,1),[some 0,none,some 1,some 2,some 5,some 4]),((0,3),[some 0,none,some 3,some 2,some 5,some 4]),((0,5),[some 0,none,some 5,some 2,some 3,some 4]),((0,6),[some 0,none,some 6,some 2,some 3,some 4]),((1,3),[some 0,some 1,none,some 3,some 2,some 5,some 4]),((1,5),[some 0,some 1,none,some 5,some 2,some 3,some 4]),((1,6),[some 0,some 1,none,some 6,some 2,some 3,some 4]),((3,5),[some 0,some 1,some 2,some 3,none,some 5,some 4]),((3,6),[some 0,some 1,some 2,some 3,none,some 6,some 4]),((5,6),[some 0,some 1,some 2,some 5,none,some 6,some 4])]⟩,
  ⟨[(0, 1), (0, 5), (0, 6), (1, 2), (2, 3), (3, 4), (3, 5), (3, 6)],[1, 2, 5, 6, 4],[1, 2, 3, 5, 0, 6],[((1,2),[some 0,some 1,none,some 2,some 3,some 4]),((1,4),[some 0,some 5,some 3,some 2,some 1,none,some 4]),((1,5),[some 0,some 1,none,some 5,some 3,some 4]),((1,6),[some 0,some 6,none,some 1,some 2,some 3,some 4]),((2,4),[some 0,some 5,some 3,some 2,none,some 4]),((2,5),[some 0,some 5,none,some 2,some 3,some 4]),((2,6),[some 0,some 6,none,some 2,some 3,some 4]),((4,5),[some 0,some 1,some 2,some 3,some 5,none,some 4]),((4,6),[some 0,some 5,some 3,some 6,none,some 4]),((5,6),[some 0,some 5,none,some 6,some 3,some 4])]⟩,
  ⟨[(0, 1), (1, 2), (1, 5), (1, 6), (2, 3), (3, 4), (4, 5)],[2, 3, 5, 6, 0],[2, 3, 4, 5, 1, 6],[((0,2),[some 0,none,some 2,some 1,some 5,some 4]),((0,3),[some 0,none,some 3,some 2,some 1,some 5,some 4]),((0,5),[some 0,none,some 5,some 1,some 2,some 3,some 4]),((0,6),[some 0,none,some 6,some 1,some 5,some 4]),((2,3),[some 0,some 1,some 2,none,some 3,some 4]),((2,5),[some 0,some 1,some 2,none,some 5,some 4]),((2,6),[some 0,some 1,some 6,none,some 2,some 3,some 4]),((3,5),[some 0,some 1,some 5,none,some 3,some 4]),((3,6),[some 0,some 1,some 6,none,some 3,some 4]),((5,6),[some 0,some 1,some 6,none,some 5,some 4])]⟩,
  ⟨[(0, 1), (0, 5), (0, 6), (1, 2), (2, 3), (2, 6), (3, 4), (4, 6)],[2, 3, 5, 6, 1],[3, 2, 6, 0, 5],[((1,2),[some 0,some 1,none,some 2,some 3,some 4]),((1,3),[some 0,some 1,none,some 3,some 2,some 6,some 4]),((1,5),[some 0,some 5,none,some 1,some 2,some 3,some 4]),((1,6),[some 0,some 1,none,some 6,some 2,some 3,some 4]),((2,3),[some 0,some 1,some 2,none,some 3,some 4]),((2,5),[some 0,some 5,none,some 2,some 3,some 4]),((2,6),[some 0,some 1,some 2,none,some 6,some 4]),((3,5),[some 0,some 5,none,some 3,some 2,some 6,some 4]),((3,6),[some 0,some 1,some 2,some 3,none,some 6,some 4]),((5,6),[some 0,some 5,none,some 6,some 2,some 3,some 4])]⟩,
  ⟨[(0, 1), (0, 5), (0, 6), (1, 2), (2, 3), (2, 5), (3, 4), (4, 5)],[2, 3, 5, 6, 1],[3, 2, 5, 0, 6],[((1,2),[some 0,some 1,none,some 2,some 3,some 4]),((1,3),[some 0,some 1,none,some 3,some 2,some 5,some 4]),((1,5),[some 0,some 1,none,some 5,some 2,some 3,some 4]),((1,6),[some 0,some 6,none,some 1,some 2,some 3,some 4]),((2,3),[some 0,some 1,some 2,none,some 3,some 4]),((2,5),[some 0,some 1,some 2,none,some 5,some 4]),((2,6),[some 0,some 6,none,some 2,some 3,some 4]),((3,5),[some 0,some 1,some 2,some 3,none,some 5,some 4]),((3,6),[some 0,some 6,none,some 3,some 2,some 5,some 4]),((5,6),[some 0,some 6,none,some 5,some 2,some 3,some 4])]⟩,
  ⟨[(0, 1), (1, 2), (1, 5), (1, 6), (2, 3), (3, 4), (3, 5), (3, 6)],[1, 2, 5, 6, 0],[2, 1, 5, 3, 6],[((0,1),[some 0,none,some 1,some 5,some 3,some 4]),((0,2),[some 0,none,some 2,some 1,some 5,some 3,some 4]),((0,5),[some 0,none,some 5,some 1,some 2,some 3,some 4]),((0,6),[some 0,none,some 6,some 1,some 2,some 3,some 4]),((1,2),[some 0,some 1,none,some 2,some 3,some 4]),((1,5),[some 0,some 1,none,some 5,some 3,some 4]),((1,6),[some 0,some 1,none,some 6,some 3,some 4]),((2,5),[some 0,some 1,some 2,none,some 5,some 3,some 4]),((2,6),[some 0,some 1,some 2,none,some 6,some 3,some 4]),((5,6),[some 0,some 1,some 5,none,some 6,some 3,some 4])]⟩
]

def Direct (M : Model) (order : List (Fin 7)) : Prop :=
  Detour (q:=4) 0 4 order (fun i j=>graph M i j=true)

instance (M : Model) (order : List (Fin 7)) : Decidable (Direct M order) := by
  unfold Direct
  infer_instance

private def found (M : Model) : Prop :=
  (∃ order∈directCatalog,Direct M order) ∨ (∃ R∈paidCatalog,Fits M R)

private instance (M : Model) : Decidable (found M) := by unfold found; infer_instance

private def checks (n : Nat) (b : Fin 7) : Bool :=
  (Odd35StockSets.enumerate n (List.finRange 6)).all fun row =>
    decide (∀ (c : Fin 7) (cross : Bool),
      let M : Model := ⟨row.toFinset,b,c,cross⟩
      Shape M → ¬(b=2 ∧ c=2) → found M)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem audit (n : Nat) (h : n≤6) (b : Fin 7) : checks n b=true := by
  have sizes : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 := by omega
  have cases : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 := by omega
  rcases sizes with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem choose (M : Model) (shape : Shape M) (ordinary : ¬(M.b=2 ∧ M.c=2)) :
    (∃ order,Direct M order) ∨ (∃ R,Verified R ∧ Fits M R) := by
  obtain ⟨row,inEnum,eq⟩ := Odd35StockSets.covers M.chords.card (List.finRange 6) M.chords rfl
    (fun i _=>List.mem_finRange i)
  have small := M.chords.card_le_univ
  rw [Fintype.card_fin] at small
  have done := of_decide_eq_true (List.all_eq_true.mp (audit M.chords.card small M.b) row inEnum)
  have result := done M.c M.cross (by cases M; simpa only [eq] using shape) ordinary
  cases M with
  | mk chords b c cross =>
    change row.toFinset=chords at eq
    rcases result with ⟨order,_,r⟩|⟨R,inCat,fit⟩
    · exact .inl ⟨order,by simpa only [eq] using r⟩
    · have verified : (paidCatalog.all fun R=>decide (Verified R))=true := by decide +kernel
      exact .inr ⟨R,of_decide_eq_true (List.all_eq_true.mp verified R inCat),by simpa only [eq] using fit⟩

#print axioms choose
end Erdos556External.C22FourSparseData
