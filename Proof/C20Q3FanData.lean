module
import all C22FourSparseData
import all C36ThreeFanData
import all Odd35StockSets

namespace Erdos556External.C20Q3FanData
open Odd35LocalRoute Odd31ThreeFanData Odd34FanData C36ThreeFanData
open C22FourSparseData (Rule)
open scoped BigOperators
set_option autoImplicit false

structure Model where
  edges : Edges
  neighbors : Finset (Fin 6)

def graph (M : Model) (i j : Fin 7) : Bool :=
  if hi : i.val < 6 then
    if hj : j.val < 6 then decide (link M.edges ⟨i.val,hi⟩ ⟨j.val,hj⟩)
    else decide ((⟨i.val,hi⟩ : Fin 6) ∈ M.neighbors)
  else if hj : j.val < 6 then decide ((⟨j.val,hj⟩ : Fin 6) ∈ M.neighbors)
  else false

def Verified (R : Rule) : Prop :=
  R.rows.length=5 ∧ R.rows.Nodup ∧
  (∀ i : Fin 4,(R.carrier.contains (R.atRow (i.castAdd 1)))=true) ∧
  Chain 0 R.carrier (fun i j=>R.allowed i j=true) ∧
  (∀ i j : Fin 5,i≠j → Detour (q:=3) (some (0:Fin 7)) (some 3)
    (R.route (R.atRow i) (R.atRow j)) (R.gain (R.atRow i) (R.atRow j)))

instance (R : Rule) : Decidable (Verified R) := by unfold Verified; infer_instance

def costQ (M : Model) (R : Rule) : Nat :=
  ∑ i : Fin 5,Fintype.card {j : Fin 4 // graph M (R.atRow i) (Fin.castAdd 3 j)=true}

def costTag (M : Model) (R : Rule) (j : Fin 3) : Nat :=
  Fintype.card {i : Fin 5 // graph M (R.atRow i) (Fin.natAdd 4 j)=true}

def shift (length : Nat) : Nat :=
  (([6,7,8,9,9,10,11,12] : List Nat)[length % 8]?).getD 0

theorem shift_le (p length : Nat) (lo : 14≤p) (hi : p≤17) (small : length≤7) :
    length+(p+2)/2≤shift length+(p+length)/5 := by
  have audit : ∀ (p : Fin 18) (l : Fin 8), 14≤p.val →
      l.val+(p.val+2)/2≤shift l.val+(p.val+l.val)/5 := by decide +kernel
  exact audit ⟨p,by omega⟩ ⟨length,by omega⟩ lo

def Fits (M : Model) (R : Rule) : Prop :=
  (R.need.all fun e=>graph M e.1 e.2)=true ∧ R.carrier.length≤7 ∧
  shift R.carrier.length+costQ M R+(∑ j : Fin 3,costTag M R j)<28

instance (M : Model) (R : Rule) : Decidable (Fits M R) := by unfold Fits; infer_instance

def Direct (M : Model) (order : List (Fin 7)) : Prop :=
  Detour (q:=3) 0 3 order (fun i j=>graph M i j=true)

instance (M : Model) (order : List (Fin 7)) : Decidable (Direct M order) := by
  unfold Direct
  infer_instance

def Choice (E : Edges) : Prop :=
  (∃ order,Detour (q:=3) 0 3 order (link E)) ∨
  ∀ F : Finset (Fin 6),0∈F ∨ 3∈F →
    (∃ order,Direct ⟨E,F⟩ order) ∨ (∃ R,Verified R ∧ Fits ⟨E,F⟩ R)

def mixedEdges (mirror wing rim joined : Bool) : Edges :=
  [(0,1),(1,2),(2,3),(0,5),(3,5)] ++
    (if mirror then [(1,4),(3,4)] else [(0,4),(2,4)]) ++
    (if wing then (if mirror then [(1,3)] else [(0,2)]) else []) ++
    (if rim then [(0,3)] else []) ++ (if joined then [(4,5)] else [])

#print axioms shift_le
end Erdos556External.C20Q3FanData
