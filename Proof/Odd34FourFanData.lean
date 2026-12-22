module
import all Odd35LowData

namespace Erdos556External.Odd34FourFanData
open Odd35LocalRoute Odd35LowData Odd35LowPattern
open scoped BigOperators
set_option autoImplicit false

structure Model where
  chords : Finset (Fin 6)
  b : Fin 7
  c : Fin 7
  cross : Bool

def chord (e : Fin 6) : Fin 5×Fin 5 :=
  (([(0,2),(0,3),(0,4),(1,3),(1,4),(2,4)] : List (Fin 5×Fin 5))[e.val]?.getD (0,0))

def profile (tag : Fin 7) : Finset (Fin 5) :=
  (([{0,2},{0,3},{0,4},{1,3},{1,4},{2,4},{0,2,4}] : List (Finset (Fin 5)))[tag.val]?.getD ∅)

def core (M : Model) (i j : Fin 5) : Bool :=
  decide (i.val+1=j.val ∨ j.val+1=i.val ∨ ∃ e∈M.chords,chord e=normalized i j)

def link (M : Model) (i : Fin 5) (j : Fin 7) : Bool :=
  if j=5 then decide (i∈profile M.b) else decide (i∈profile M.c)

def graph (M : Model) (i j : Fin 7) : Bool :=
  match coreOf (q:=4) i,coreOf (q:=4) j with
  | some a,some b => core M a b
  | some a,none => link M a j
  | none,some b => link M b i
  | none,none => decide (i≠j) && M.cross

def Shape (M : Model) : Prop := 2≤(profile M.b∩profile M.c).card

instance (M : Model) : Decidable (Shape M) := by unfold Shape; infer_instance

def Residual (M : Model) : Prop :=
  profile M.b={0,4} ∧ profile M.c={0,4} ∧
    (((0 : Fin 6)∉M.chords ∧ 5∉M.chords) ∨ (M.cross=true ∧ ({0,1,3,4,5} : Finset (Fin 6))⊆M.chords))

instance (M : Model) : Decidable (Residual M) := by unfold Residual; infer_instance

structure Rule where
  need : List (Fin 7×Fin 7)
  payload : Cover 4

def allowed (R : Rule) (i j : Fin 7) : Bool :=
  R.need.any fun p=>sameEdge i j p.1 p.2

def gain (R : Rule) (x y : Fin 7) : Option (Fin 7)→Option (Fin 7)→Prop
  | some i,some j => allowed R i j=true
  | some i,none | none,some i => i=x ∨ i=y
  | none,none => False

instance (R : Rule) (x y : Fin 7) (i j : Option (Fin 7)) : Decidable (gain R x y i j) := by
  cases i <;> cases j <;> unfold gain <;> infer_instance

def Verified (R : Rule) : Prop :=
  R.payload.rows.Nodup ∧
  (R.payload.rows.all (fun i=>R.payload.carrier.contains i)=true) ∧
  Chain 0 R.payload.carrier (fun i j=>allowed R i j=true) ∧
  (R.payload.rows.all (fun i=>R.payload.rows.all (fun j=>decide (i≠j →
    Detour (q:=4) (some (0:Fin 7)) (some 4) (R.payload.openAt i j) (gain R i j))))=true)

instance (R : Rule) : Decidable (Verified R) := by unfold Verified; infer_instance

def costQ (M : Model) (R : Rule) : Nat :=
  ∑ i : Fin R.payload.rows.length,
    Fintype.card {j : Fin 5 // graph M (R.payload.atRow i) (Fin.castAdd 2 j)=true}

def costExtra (M : Model) (R : Rule) (j : Fin 2) : Nat :=
  Fintype.card {i : Fin R.payload.rows.length // graph M (R.payload.atRow i) (extTag 4 j)=true}

def Fits (M : Model) (R : Rule) : Prop :=
  (R.need.all fun e=>graph M e.1 e.2)=true ∧
  ((R.payload.rows.length=5 ∧ R.payload.carrier.length≤7) ∨
  (R.payload.rows.length=4 ∧ R.payload.carrier.length+costQ M R+costExtra M R 0+costExtra M R 1≤19))

instance (M : Model) (R : Rule) : Decidable (Fits M R) := by unfold Fits; infer_instance

private def directCatalog : List (List (Fin 7)) := [[0, 5, 6, 2, 3, 4], [0, 1, 3, 2, 5, 4], [0, 6, 2, 1, 3, 4], [0, 1, 2, 5, 6, 4], [0, 5, 3, 2, 1, 4], [0, 1, 5, 6, 3, 4], [0, 3, 2, 1, 5, 4], [0, 2, 1, 5, 3, 4], [0, 5, 6, 3, 2, 4], [0, 1, 5, 3, 2, 4], [0, 2, 1, 5, 6, 4], [0, 5, 3, 1, 2, 4], [0, 2, 3, 1, 5, 4]]
private def paidCatalog : List Rule := [
  ⟨[(0, 1), (0, 5), (1, 2), (2, 3), (2, 5), (3, 4)], ⟨[1, 2, 3, 5], [1, 0, 5, 2, 3], [((1,2),[some 0,some 1,none,some 2,some 3,some 4]),((2,5),[some 0,some 5,none,some 2,some 3,some 4]),((1,3),[some 0,some 5,some 2,some 1,none,some 3,some 4]),((1,5),[some 0,some 1,none,some 5,some 2,some 3,some 4]),((3,5),[some 0,some 1,some 2,some 5,none,some 3,some 4]),((2,3),[some 0,some 1,some 2,none,some 3,some 4])], []⟩⟩,
  ⟨[(0, 1), (0, 2), (1, 2), (2, 3), (3, 4), (4, 6)], ⟨[1, 2, 3, 6], [1, 2, 3, 4, 6], [((1,2),[some 0,some 1,none,some 2,some 3,some 4]),((2,3),[some 0,some 1,some 2,none,some 3,some 4]),((2,6),[some 0,some 1,some 2,none,some 6,some 4]),((1,3),[some 0,some 2,some 1,none,some 3,some 4]),((1,6),[some 0,some 2,some 1,none,some 6,some 4]),((3,6),[some 0,some 2,some 3,none,some 6,some 4])], []⟩⟩,
  ⟨[(0, 1), (0, 6), (1, 2), (2, 3), (2, 4), (3, 4)], ⟨[1, 2, 3, 6], [3, 2, 1, 0, 6], [((1,2),[some 0,some 1,none,some 2,some 3,some 4]),((2,6),[some 0,some 6,none,some 2,some 3,some 4]),((1,3),[some 0,some 1,none,some 3,some 2,some 4]),((2,3),[some 0,some 1,some 2,none,some 3,some 4]),((3,6),[some 0,some 6,none,some 3,some 2,some 4]),((1,6),[some 0,some 6,none,some 1,some 2,some 4])], []⟩⟩,
  ⟨[(0, 1), (1, 2), (2, 3), (2, 6), (3, 4), (4, 5), (4, 6)], ⟨[2, 3, 5, 6], [3, 2, 6, 4, 5], [((3,6),[some 0,some 1,some 2,some 3,none,some 6,some 4]),((2,3),[some 0,some 1,some 2,none,some 3,some 4]),((2,6),[some 0,some 1,some 2,none,some 6,some 4]),((3,5),[some 0,some 1,some 2,some 3,none,some 5,some 4]),((5,6),[some 0,some 1,some 2,some 6,none,some 5,some 4]),((2,5),[some 0,some 1,some 2,none,some 5,some 4])], []⟩⟩,
  ⟨[(0, 1), (0, 5), (1, 2), (2, 3), (3, 4), (3, 5)], ⟨[1, 2, 4, 5], [2, 1, 0, 5, 3, 4], [((1,2),[some 0,some 1,none,some 2,some 3,some 4]),((1,4),[some 0,some 5,some 3,some 2,some 1,none,some 4]),((1,5),[some 0,some 1,none,some 5,some 3,some 4]),((2,4),[some 0,some 5,some 3,some 2,none,some 4]),((2,5),[some 0,some 5,none,some 2,some 3,some 4]),((4,5),[some 0,some 1,some 2,some 3,some 5,none,some 4])], []⟩⟩,
  ⟨[(0, 1), (1, 2), (1, 5), (2, 3), (3, 4), (4, 5)], ⟨[0, 2, 3, 5], [0, 1, 2, 3, 4, 5], [((2,3),[some 0,some 1,some 2,none,some 3,some 4]),((0,2),[some 0,none,some 2,some 1,some 5,some 4]),((0,3),[some 0,none,some 3,some 2,some 1,some 5,some 4]),((0,5),[some 0,none,some 5,some 1,some 2,some 3,some 4]),((2,5),[some 0,some 1,some 2,none,some 5,some 4]),((3,5),[some 0,some 1,some 5,none,some 3,some 4])], []⟩⟩,
  ⟨[(0, 1), (1, 2), (1, 5), (2, 3), (3, 4), (3, 5)], ⟨[0, 1, 2, 5], [0, 1, 2, 3, 5], [((1,2),[some 0,some 1,none,some 2,some 3,some 4]),((1,5),[some 0,some 1,none,some 5,some 3,some 4]),((0,2),[some 0,none,some 2,some 1,some 5,some 3,some 4]),((0,5),[some 0,none,some 5,some 1,some 2,some 3,some 4]),((2,5),[some 0,some 1,some 2,none,some 5,some 3,some 4]),((0,1),[some 0,none,some 1,some 2,some 3,some 4])], []⟩⟩,
  ⟨[(0, 5), (0, 6), (1, 2), (1, 4), (2, 3), (2, 5), (2, 6), (3, 4)], ⟨[0, 1, 3, 5, 6], [1, 4, 3, 2, 5, 0, 6], [((0,1),[some 0,none,some 1,some 2,some 3,some 4]),((0,3),[some 0,none,some 3,some 2,some 1,some 4]),((0,5),[some 0,none,some 5,some 2,some 1,some 4]),((0,6),[some 0,none,some 6,some 2,some 1,some 4]),((1,5),[some 0,some 5,none,some 1,some 2,some 3,some 4]),((1,6),[some 0,some 5,some 2,some 6,none,some 1,some 4]),((3,5),[some 0,some 5,none,some 3,some 2,some 1,some 4]),((3,6),[some 0,some 5,some 2,some 6,none,some 3,some 4]),((1,3),[some 0,some 5,some 2,some 1,none,some 3,some 4]),((5,6),[some 0,some 5,none,some 6,some 2,some 1,some 4])], []⟩⟩
]

def Direct (M : Model) (order : List (Fin 7)) : Prop :=
  Detour (q:=4) 0 4 order (fun i j=>graph M i j=true)

instance (M : Model) (order : List (Fin 7)) : Decidable (Direct M order) := by
  unfold Direct
  infer_instance

private def found (M : Model) : Prop :=
  (∃ order∈directCatalog,Direct M order) ∨ (∃ R∈paidCatalog,Fits M R) ∨ Residual M

private instance (M : Model) : Decidable (found M) := by unfold found; infer_instance

private def checks (n : Nat) (b : Fin 7) : Bool :=
  (Odd35StockSets.enumerate n (List.finRange 6)).all fun row =>
    decide (∀ (c : Fin 7) (cross : Bool),
      let M : Model := ⟨row.toFinset,b,c,cross⟩
      Shape M → found M)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem audit (n : Nat) (h : n≤6) (b : Fin 7) : checks n b=true := by
  have sizes : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 := by omega
  have cases : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 := by omega
  rcases sizes with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem choose (M : Model) (shape : Shape M) :
    (∃ order,Direct M order) ∨ (∃ R,Verified R ∧ Fits M R) ∨ Residual M := by
  obtain ⟨row,inEnum,eq⟩ := Odd35StockSets.covers M.chords.card (List.finRange 6) M.chords rfl
    (fun i _=>List.mem_finRange i)
  have small := M.chords.card_le_univ
  rw [Fintype.card_fin] at small
  have done := of_decide_eq_true (List.all_eq_true.mp (audit M.chords.card small M.b) row inEnum)
  have result := done M.c M.cross (by cases M; simpa only [eq] using shape)
  cases M with
  | mk chords b c cross =>
    change row.toFinset=chords at eq
    rcases result with ⟨order,_,r⟩|⟨R,inCat,fit⟩|residual
    · exact .inl ⟨order,by simpa only [eq] using r⟩
    · have verified : (paidCatalog.all fun R=>decide (Verified R))=true := by decide +kernel
      exact .inr (.inl ⟨R,of_decide_eq_true (List.all_eq_true.mp verified R inCat),by simpa only [eq] using fit⟩)
    exact .inr (.inr (by simpa only [eq] using residual))

#print axioms choose
end Erdos556External.Odd34FourFanData
