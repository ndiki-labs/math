module
import all C32Q3BareKeep
namespace Erdos556External.C16FourLineBound
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Odd35LocalRoute
open Odd29ContactRoutes 
open PathDoubleSweep (contacts)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 65536
universe u

def gap (x y : Nat) := x-y+(y-x)

def mask (r s : Fin 5) : Nat :=
  let d:=gap r.val s.val
  if d=0 then 2 else 3 * 2^d

def conflict (r s : Fin 5) (d : Nat) := (mask r s).testBit d

def edges : Edges 5 := [(0,1),(1,2),(2,3),(3,4)]

def walk (r s : Fin 5) (d : Nat) : List (Fin 5) :=
  match r.val,s.val,d with
  | 0,0,1 => [0]
  | 1,1,1 => [1]
  | 2,2,1 => [2]
  | 3,3,1 => [3]
  | 4,4,1 => [4]
  | 0,1,1 => [0, 1]
  | 0,1,2 => [0, 1]
  | 1,0,1 => [1, 0]
  | 1,0,2 => [1, 0]
  | 1,2,1 => [1, 2]
  | 1,2,2 => [1, 2]
  | 2,1,1 => [2, 1]
  | 2,1,2 => [2, 1]
  | 2,3,1 => [2, 3]
  | 2,3,2 => [2, 3]
  | 3,2,1 => [3, 2]
  | 3,2,2 => [3, 2]
  | 3,4,1 => [3, 4]
  | 3,4,2 => [3, 4]
  | 4,3,1 => [4, 3]
  | 4,3,2 => [4, 3]
  | 0,2,2 => [0, 1, 2]
  | 0,2,3 => [0, 1, 2]
  | 1,3,2 => [1, 2, 3]
  | 1,3,3 => [1, 2, 3]
  | 2,0,2 => [2, 1, 0]
  | 2,0,3 => [2, 1, 0]
  | 2,4,2 => [2, 3, 4]
  | 2,4,3 => [2, 3, 4]
  | 3,1,2 => [3, 2, 1]
  | 3,1,3 => [3, 2, 1]
  | 4,2,2 => [4, 3, 2]
  | 4,2,3 => [4, 3, 2]
  | 0,3,3 => [0, 1, 2, 3]
  | 0,3,4 => [0, 1, 2, 3]
  | 1,4,3 => [1, 2, 3, 4]
  | 1,4,4 => [1, 2, 3, 4]
  | 3,0,3 => [3, 2, 1, 0]
  | 3,0,4 => [3, 2, 1, 0]
  | 4,1,3 => [4, 3, 2, 1]
  | 4,1,4 => [4, 3, 2, 1]
  | 0,4,4 => [0, 1, 2, 3, 4]
  | 0,4,5 => [0, 1, 2, 3, 4]
  | 4,0,4 => [4, 3, 2, 1, 0]
  | 4,0,5 => [4, 3, 2, 1, 0]
  | _,_,_ => []

theorem certificate (r s : Fin 5) (d : Fin 6) :
    conflict r s d.val=true →
      let R := walk r s d.val
      (0<d.val ∧ d.val≤R.length ∧ R.length≤d.val+1 ∧
       atIndex 0 R 0=r ∧ atIndex 0 R (R.length-1)=s ∧ Chain 0 R (adjacency edges)) := by
  revert r s d
  decide +kernel

theorem restrict : ∀ (r s : Fin 5) (d : Fin 16), conflict r s d.val=true → 0<d.val ∧ d.val<6 := by
  decide +kernel

theorem flip : ∀ (r s : Fin 5) (d : Fin 16), conflict r s d.val=conflict s r d.val := by
  decide +kernel

def cap (p i g : Nat) := p+1+(if p=13 ∧ g=7 then 1 else 0)

def getPlan (k : Nat) : List Nat :=
  match k with
  | 0 => [0, 2, 3, 4, 5, 99, 99, 2, 3, 4, 99, 99, 99, 2, 3, 99, 99, 99, 99, 2, 5, 99, 99, 99, 99, 5, 10, 99, 99, 99, 7, 9, 6, 99, 99, 7, 6, 9, 8, 1, 6, 7, 8, 99, 99, 6, 8, 99, 99, 9, 8, 99, 99, 7, 9]
  | 1 => [99, 99, 2, 3, 4, 0, 2, 3, 4, 8, 99, 99, 3, 4, 8, 99, 99, 99, 8, 10, 99, 99, 99, 99, 10, 4, 99, 99, 99, 99, 8, 9, 99, 99, 99, 7, 9, 5, 99, 99, 7, 5, 9, 6, 1, 5, 7, 6, 99, 99, 5, 6, 99, 99, 9]
  | 2 => [7, 99, 99, 6, 3, 99, 99, 6, 3, 9, 0, 6, 7, 3, 9, 99, 99, 3, 7, 8, 99, 99, 99, 7, 8, 99, 99, 99, 99, 4, 9, 99, 99, 99, 99, 10, 8, 99, 99, 99, 8, 4, 5, 99, 99, 4, 10, 5, 2, 1, 4, 5, 2, 99, 99]
  | 3 => [8, 6, 99, 99, 7, 8, 99, 99, 9, 7, 99, 99, 6, 7, 9, 0, 10, 7, 6, 9, 99, 99, 10, 8, 6, 99, 99, 99, 10, 3, 99, 99, 99, 99, 10, 2, 99, 99, 99, 99, 4, 2, 99, 99, 99, 3, 4, 2, 99, 99, 3, 4, 5, 2, 1]
  | 4 => [0, 2, 3, 4, 5, 99, 99, 2, 3, 4, 99, 99, 99, 2, 3, 99, 99, 99, 99, 2, 5, 99, 99, 99, 99, 5, 10, 99, 99, 99, 9, 11, 10, 99, 99, 8, 9, 10, 7, 1, 6, 8, 7, 99, 99, 6, 7, 99, 99, 10, 7, 99, 99, 8, 9, 99, 99, 6, 8, 9]
  | 5 => [99, 99, 9, 3, 4, 0, 2, 3, 9, 4, 99, 99, 2, 4, 9, 99, 99, 99, 2, 9, 99, 99, 99, 99, 2, 4, 99, 99, 99, 99, 8, 10, 99, 99, 99, 6, 8, 5, 99, 99, 6, 5, 8, 7, 1, 5, 6, 7, 99, 99, 5, 7, 99, 99, 8, 7, 99, 99, 6, 8]
  | 6 => [6, 99, 99, 4, 2, 99, 99, 4, 8, 2, 0, 4, 6, 2, 8, 99, 99, 2, 6, 8, 99, 99, 99, 6, 10, 99, 99, 99, 99, 6, 9, 99, 99, 99, 99, 9, 10, 99, 99, 99, 7, 9, 3, 99, 99, 7, 3, 9, 5, 1, 3, 7, 5, 99, 99, 3, 5, 99, 99, 9]
  | 7 => [7, 5, 99, 99, 6, 7, 99, 99, 6, 8, 99, 99, 6, 5, 8, 0, 6, 7, 8, 5, 99, 99, 8, 7, 5, 99, 99, 99, 10, 7, 99, 99, 99, 99, 3, 2, 99, 99, 99, 99, 9, 2, 99, 99, 99, 9, 3, 2, 99, 99, 3, 9, 4, 2, 1, 3, 4, 9, 99, 99]
  | 8 => [8, 9, 3, 99, 99, 9, 8, 99, 99, 7, 9, 99, 99, 7, 3, 99, 99, 7, 8, 3, 0, 7, 10, 11, 8, 99, 99, 10, 11, 8, 99, 99, 99, 10, 4, 99, 99, 99, 99, 10, 2, 99, 99, 99, 99, 5, 2, 99, 99, 99, 4, 5, 2, 99, 99, 4, 5, 6, 2, 1]
  | 9 => [0, 2, 4, 5, 6, 99, 99, 2, 4, 5, 99, 99, 99, 2, 4, 99, 99, 99, 99, 2, 6, 99, 99, 99, 99, 6, 7, 99, 99, 99, 11, 12, 7, 99, 99, 10, 11, 12, 7, 1, 9, 10, 11, 99, 99, 8, 9, 99, 99, 7, 3, 99, 99, 10, 11, 99, 99, 8, 9, 10, 99, 3, 8, 9, 10]
  | 10 => [99, 99, 2, 3, 4, 0, 2, 3, 4, 11, 99, 99, 3, 4, 11, 99, 99, 99, 11, 9, 99, 99, 99, 99, 9, 4, 99, 99, 99, 99, 11, 10, 99, 99, 99, 8, 9, 10, 99, 99, 7, 8, 10, 6, 1, 5, 7, 6, 99, 99, 5, 6, 99, 99, 10, 6, 99, 99, 7, 8, 99, 99, 5, 7, 8]
  | 11 => [6, 99, 99, 3, 2, 99, 99, 3, 2, 10, 0, 3, 6, 2, 10, 99, 99, 2, 6, 9, 99, 99, 99, 6, 9, 99, 99, 99, 99, 6, 10, 99, 99, 99, 99, 8, 9, 99, 99, 99, 5, 8, 4, 99, 99, 5, 4, 8, 7, 1, 4, 5, 7, 99, 99, 4, 7, 99, 99, 8, 7, 99, 99, 5, 8]
  | 12 => [6, 3, 99, 99, 4, 9, 99, 99, 7, 4, 99, 99, 6, 3, 7, 0, 9, 4, 6, 3, 99, 99, 9, 6, 3, 99, 99, 99, 9, 6, 99, 99, 99, 99, 9, 10, 99, 99, 99, 99, 10, 11, 99, 99, 99, 8, 10, 2, 99, 99, 8, 2, 10, 5, 1, 2, 8, 5, 99, 99, 2, 5, 99, 99, 10]
  | 13 => [7, 8, 3, 99, 99, 7, 8, 99, 99, 6, 9, 99, 99, 6, 3, 99, 99, 6, 8, 3, 0, 6, 9, 7, 8, 99, 99, 9, 10, 7, 99, 99, 99, 9, 11, 99, 99, 99, 99, 4, 10, 99, 99, 99, 99, 10, 11, 99, 99, 99, 11, 4, 5, 99, 99, 11, 4, 5, 2, 1, 4, 5, 2, 99, 99]
  | 14 => [7, 8, 9, 3, 99, 12, 7, 8, 99, 99, 9, 12, 99, 99, 3, 9, 99, 99, 7, 8, 99, 99, 11, 12, 7, 0, 10, 11, 12, 7, 99, 99, 10, 11, 12, 99, 99, 99, 10, 4, 99, 99, 99, 99, 10, 2, 99, 99, 99, 99, 5, 2, 99, 99, 99, 4, 5, 2, 99, 99, 4, 5, 6, 2, 1]
  | 15 => [0, 2, 4, 5, 6, 99, 99, 2, 4, 5, 99, 99, 99, 2, 4, 99, 99, 99, 99, 2, 6, 99, 99, 99, 99, 6, 7, 99, 99, 99, 12, 13, 7, 99, 99, 12, 14, 13, 7, 1, 11, 12, 13, 99, 99, 14, 11, 99, 99, 3, 9, 99, 99, 3, 8, 99, 99, 3, 8, 10, 99, 3, 8, 11, 10, 3, 8, 9, 10, 11]
  | 16 => [99, 99, 10, 4, 5, 0, 2, 4, 10, 5, 99, 99, 2, 5, 10, 99, 99, 99, 2, 10, 99, 99, 99, 99, 2, 5, 99, 99, 99, 99, 11, 6, 99, 99, 99, 11, 12, 6, 99, 99, 9, 11, 12, 6, 1, 8, 9, 11, 99, 99, 7, 8, 99, 99, 6, 3, 99, 99, 9, 11, 99, 99, 7, 8, 9, 99, 3, 7, 8, 9]
  | 17 => [6, 99, 99, 4, 2, 99, 99, 4, 9, 2, 0, 4, 6, 2, 9, 99, 99, 2, 6, 9, 99, 99, 99, 6, 11, 99, 99, 99, 99, 6, 10, 99, 99, 99, 99, 12, 10, 99, 99, 99, 8, 11, 10, 99, 99, 7, 8, 10, 5, 1, 3, 7, 5, 99, 99, 3, 5, 99, 99, 10, 5, 99, 99, 7, 8, 99, 99, 3, 7, 8]
  | 18 => [6, 2, 99, 99, 3, 6, 99, 99, 12, 3, 99, 99, 12, 2, 7, 0, 11, 3, 7, 2, 99, 99, 7, 6, 2, 99, 99, 99, 10, 6, 99, 99, 99, 99, 11, 7, 99, 99, 99, 99, 9, 10, 99, 99, 99, 5, 9, 4, 99, 99, 5, 4, 9, 8, 1, 4, 5, 8, 99, 99, 4, 8, 99, 99, 9, 8, 99, 99, 5, 9]
  | 19 => [6, 7, 2, 99, 99, 7, 6, 99, 99, 4, 7, 99, 99, 4, 2, 99, 99, 4, 6, 2, 0, 4, 9, 12, 6, 99, 99, 9, 10, 6, 99, 99, 99, 9, 12, 99, 99, 99, 99, 9, 10, 99, 99, 99, 99, 10, 11, 99, 99, 99, 8, 11, 3, 99, 99, 8, 3, 11, 5, 1, 3, 8, 5, 99, 99, 3, 5, 99, 99, 11]
  | 20 => [6, 7, 8, 2, 99, 6, 8, 7, 99, 99, 8, 6, 99, 99, 2, 8, 99, 99, 13, 7, 99, 99, 11, 6, 7, 0, 9, 11, 12, 6, 99, 99, 9, 11, 12, 99, 99, 99, 9, 11, 99, 99, 99, 99, 4, 3, 99, 99, 99, 99, 10, 3, 99, 99, 99, 10, 4, 3, 99, 99, 4, 10, 5, 3, 1, 4, 5, 10, 99, 99]
  | 21 => [7, 8, 9, 10, 3, 7, 8, 9, 3, 99, 12, 7, 3, 99, 99, 10, 3, 99, 99, 9, 3, 99, 99, 7, 8, 99, 99, 13, 12, 7, 0, 11, 13, 12, 14, 99, 99, 11, 13, 12, 99, 99, 99, 11, 4, 99, 99, 99, 99, 5, 2, 99, 99, 99, 99, 6, 2, 99, 99, 99, 4, 5, 2, 99, 99, 4, 5, 6, 2, 1]
  | 22 => [0, 2, 6, 4, 5, 99, 99, 2, 5, 4, 6, 99, 99, 2, 4, 99, 5, 99, 99, 2, 99, 99, 11, 99, 99, 5, 99, 99, 11, 99, 12, 10, 99, 99, 11, 13, 12, 10, 99, 99, 9, 13, 12, 10, 1, 8, 9, 12, 99, 99, 7, 8, 99, 99, 10, 3, 99, 99, 9, 12, 99, 99, 7, 8, 9, 99, 3, 7, 8, 9]
  | 23 => [99, 99, 3, 5, 2, 0, 3, 5, 9, 2, 99, 99, 5, 2, 9, 3, 99, 99, 11, 9, 99, 2, 99, 99, 13, 99, 99, 10, 99, 99, 11, 99, 99, 10, 99, 11, 12, 99, 99, 6, 8, 13, 12, 99, 99, 7, 8, 12, 6, 1, 4, 7, 6, 99, 99, 4, 6, 99, 99, 12, 6, 99, 99, 7, 8, 99, 99, 4, 7, 8]
  | 24 => [4, 99, 99, 5, 2, 99, 99, 5, 9, 2, 0, 4, 5, 2, 9, 99, 99, 2, 10, 9, 5, 99, 99, 4, 11, 99, 10, 99, 99, 4, 99, 99, 11, 99, 99, 10, 99, 99, 6, 99, 8, 11, 99, 99, 7, 3, 8, 6, 99, 99, 3, 6, 7, 12, 1, 6, 3, 12, 99, 99, 7, 12, 99, 99, 8, 7, 99, 99, 3, 8]
  | 25 => [4, 2, 99, 99, 5, 4, 99, 99, 5, 6, 99, 99, 5, 2, 6, 0, 5, 4, 6, 2, 99, 99, 6, 4, 2, 5, 99, 99, 11, 4, 99, 9, 99, 99, 11, 99, 99, 9, 99, 99, 7, 99, 99, 9, 99, 10, 7, 99, 99, 9, 12, 10, 3, 99, 99, 8, 3, 10, 7, 1, 3, 8, 10, 99, 99, 3, 8, 99, 99, 7]
  | 26 => [6, 7, 2, 99, 99, 6, 7, 99, 99, 8, 9, 99, 99, 8, 2, 99, 99, 6, 7, 2, 0, 8, 9, 6, 7, 99, 99, 9, 11, 6, 8, 99, 99, 9, 10, 99, 11, 99, 99, 9, 99, 99, 10, 99, 99, 11, 99, 99, 4, 99, 12, 10, 99, 99, 3, 10, 4, 5, 99, 99, 4, 12, 5, 3, 1, 4, 5, 3, 99, 99]
  | 27 => [7, 8, 9, 2, 99, 7, 8, 2, 99, 99, 8, 2, 99, 99, 9, 2, 99, 99, 10, 9, 99, 99, 10, 7, 11, 0, 10, 13, 11, 7, 99, 99, 11, 13, 12, 10, 99, 99, 12, 13, 99, 11, 99, 99, 4, 99, 99, 12, 99, 99, 3, 99, 99, 5, 99, 12, 3, 99, 99, 6, 4, 5, 3, 99, 99, 4, 5, 6, 3, 1]
  | _ => []
def width (x : Fin 5) := if x=4 then 8 else 7
def path (x : Fin 5) := min (10+x.val) 13
def plan (x : Fin 5) (i : Nat) := getPlan ((([0,4,9,15,22] : List Nat)[x.val]?).getD 0+i)
def charge (R : List Nat) (a : Fin 5) {p : Nat} (j : Fin (p+1)) := (R[5*j.val+a.val]?).getD 99

def Valid (p i g : Nat) (R : List Nat) : Prop :=
  ∀ (a : Fin 5) (j : Fin (p+1)),
    conflict a 0 (gap j.val i)=false → conflict a 4 (gap j.val (i+g))=false →
    charge R a j<cap p i g ∧
    ∀ (b : Fin 5) (k : Fin (p+1)),charge R a j=charge R b k →
      (a=b ∧ j=k) ∨ conflict a b (gap j.val k.val)=true
instance (p i g : Nat) (R : List Nat) : Decidable (Valid p i g R) := by unfold Valid;infer_instance

def Ready (x : Fin 5) : Prop :=
  ∀ i : Fin (path x+1-width x),Valid (path x) i.val (width x) (plan x i.val)
instance (x : Fin 5) : Decidable (Ready x) := by unfold Ready;infer_instance

theorem ready (x : Fin 5) : Ready x := by
  fin_cases x <;> decide +kernel

theorem paid (p i g : Nat) (lo : 10≤p) (hi : p≤13)
    (shape : g=7 ∨ (p=13 ∧ g=8)) (fit : i+g≤p) : ∃ R,Valid p i g R := by
  have key : ∃ x : Fin 5,p=path x ∧ g=width x := by
    rcases shape with rfl|⟨rfl,rfl⟩
    · have options : p=10 ∨ p=11 ∨ p=12 ∨ p=13 := by omega
      rcases options with rfl|rfl|rfl|rfl
      · exact ⟨0,rfl,rfl⟩
      · exact ⟨1,rfl,rfl⟩
      · exact ⟨2,rfl,rfl⟩
      exact ⟨3,rfl,rfl⟩
    exact ⟨4,rfl,rfl⟩
  obtain ⟨x,rfl,rfl⟩ := key
  exact ⟨_,ready x ⟨i,by omega⟩⟩

theorem score {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 5) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (lo : 10≤p) (hi : p≤13)
    (i j : Fin (p+1)) (sep : i.val+7=j.val ∨ (p=13 ∧ i.val+8=j.val))
    (left : G.Adj (P.vertex i) (Q.vertex 0)) (right : G.Adj (Q.vertex 4) (P.vertex j)) :
    (∑ r : Fin 5,contacts P (Q.vertex r))≤cap p i.val (j.val-i.val) := by
  classical
  have physical (a b : Fin 5) (h : adjacency edges a b) : G.Adj (Q.vertex a) (Q.vertex b) := by
    have first (a b : Fin 5) (e : (a,b)∈edges) : G.Adj (Q.vertex a) (Q.vertex b) := by
      simp [edges] at e
      rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact Q.step 0
      · exact Q.step 1
      · exact Q.step 2
      · exact Q.step 3
    exact h.elim (first a b) (fun e=>(first b a e).symm)
  have ordered (r s : Fin 5) (x y : Fin (p+1)) (order : x.val<y.val)
      (hitX : G.Adj (Q.vertex r) (P.vertex x)) (hitY : G.Adj (Q.vertex s) (P.vertex y))
      (edge : conflict r s (y.val-x.val)=true) : False := by
    have ready := restrict r s ⟨y.val-x.val,by have := y.isLt;omega⟩ edge
    let d := y.val-x.val
    obtain ⟨low,small,high,first,last,chain⟩ := certificate r s ⟨d,ready.2⟩ edge
    let R := walk r s d
    let n := R.length-1
    have size : R.length=n+1 := by
      change 0<d at low
      change d≤R.length at small
      dsimp [n]
      omega
    obtain ⟨T,tags⟩ := carrier G Q.vertex Q.injective 0 R (adjacency edges) chain physical n size
    have clear (a : Fin (p+1)) (b : Fin (n+1)) : P.vertex a≠T.vertex b := by
      rw [tags]; exact apart a _
    have start : T.vertex ⟨0,by omega⟩=Q.vertex r := by rw [tags]; exact congrArg _ first
    have finish : T.vertex ⟨n,by omega⟩=Q.vertex s := by rw [tags]; exact congrArg _ last
    change d≤R.length at small
    change R.length≤d+1 at high
    exact standard (bridge_detour P T clear x y order
      (by dsimp [d] at small high;omega) (by dsimp [d] at small high;omega)
      (by rw [start];exact hitX.symm) (by rwa [finish]))
  have excluded (r s : Fin 5) (x y : Fin (p+1))
      (hitX : G.Adj (Q.vertex r) (P.vertex x)) (hitY : G.Adj (Q.vertex s) (P.vertex y)) :
      conflict r s (gap x.val y.val)=false := by
    by_contra! bad
    have edge : conflict r s (gap x.val y.val)=true := by simpa using bad
    have width : gap x.val y.val<16 := by unfold gap;have := x.isLt;have := y.isLt;omega
    have pos : 0<gap x.val y.val := (restrict _ _ ⟨_,width⟩ edge).1
    by_cases e : x.val<y.val
    · rw [show gap x.val y.val=y.val-x.val by unfold gap;omega] at edge
      exact ordered r s x y e hitX hitY edge
    have opposite : conflict s r (gap x.val y.val)=true := (flip r s ⟨_,width⟩).symm.trans edge
    rw [show gap x.val y.val=x.val-y.val by unfold gap;omega] at opposite
    unfold gap at pos
    exact ordered s r y x (by omega) hitY hitX opposite
  let g := j.val-i.val
  have meets : i.val+g=j.val := by unfold g; omega
  obtain ⟨R,verified⟩ := paid p i.val g lo hi (by omega) (by omega)
  let C := {a : Fin 5 × Fin (p+1) // G.Adj (Q.vertex a.1) (P.vertex a.2)}
  have first (a : C) := excluded _ _ _ _ a.property left.symm
  have last (a : C) : conflict a.val.1 4 (gap a.val.2.val (i.val+g))=false := by
    rw [meets];exact excluded _ _ _ _ a.property right
  let encode (a : C) : Fin (cap p i.val g) := ⟨charge R a.val.1 a.val.2,(verified _ _ (first a) (last a)).1⟩
  have once : Function.Injective encode := by
    intro a b same
    have eq : charge R a.val.1 a.val.2=charge R b.val.1 b.val.2 := congrArg Fin.val same
    rcases (verified _ _ (first a) (last a)).2 _ _ eq with ⟨row,col⟩|failure
    · exact Subtype.ext (Prod.ext row col)
    exact Bool.noConfusion ((excluded _ _ _ _ a.property b.property).symm.trans failure)
  let index : C ≃ (Σ r : Fin 5,{k : Fin (p+1) // G.Adj (Q.vertex r) (P.vertex k)}) :=
    ⟨fun a=>⟨a.val.1,⟨a.val.2,a.property⟩⟩,fun a=>⟨(a.1,a.2.val),a.2.property⟩,
     fun _=>rfl,fun _=>rfl⟩
  have cardRows := Fintype.card_congr index
  rw [Fintype.card_sigma] at cardRows
  change Fintype.card C=(∑ r : Fin 5,contacts P (Q.vertex r)) at cardRows
  have bound := Fintype.card_le_of_injective encode once
  rw [Fintype.card_fin,cardRows] at bound
  exact bound

#print axioms score
end Erdos556External.C16FourLineBound

namespace Erdos556External.C16FourCycleBound
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Odd35LocalRoute
open Odd29ContactRoutes 
open PathDoubleSweep (contacts)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 65536
universe u

def gap (x y : Nat) := x-y+(y-x)

def mask (r s : Fin 5) : Nat :=
  let d:=gap r.val s.val
  if d=0 then 2 else if d=1 ∨ d=4 then 54 else 28

def conflict (r s : Fin 5) (d : Nat) := (mask r s).testBit d

def edges : Edges 5 := [(0,1),(1,2),(2,3),(3,4),(4,0)]

def walk (r s : Fin 5) (d : Nat) : List (Fin 5) :=
  match r.val,s.val,d with
  | 0,0,1 => [0]
  | 0,1,1 => [0, 1]
  | 0,1,2 => [0, 1]
  | 0,1,4 => [0, 4, 3, 2, 1]
  | 0,1,5 => [0, 4, 3, 2, 1]
  | 0,2,2 => [0, 1, 2]
  | 0,2,3 => [0, 4, 3, 2]
  | 0,2,4 => [0, 4, 3, 2]
  | 0,3,2 => [0, 4, 3]
  | 0,3,3 => [0, 1, 2, 3]
  | 0,3,4 => [0, 1, 2, 3]
  | 0,4,1 => [0, 4]
  | 0,4,2 => [0, 4]
  | 0,4,4 => [0, 1, 2, 3, 4]
  | 0,4,5 => [0, 1, 2, 3, 4]
  | 1,0,1 => [1, 0]
  | 1,0,2 => [1, 0]
  | 1,0,4 => [1, 2, 3, 4, 0]
  | 1,0,5 => [1, 2, 3, 4, 0]
  | 1,1,1 => [1]
  | 1,2,1 => [1, 2]
  | 1,2,2 => [1, 2]
  | 1,2,4 => [1, 0, 4, 3, 2]
  | 1,2,5 => [1, 0, 4, 3, 2]
  | 1,3,2 => [1, 2, 3]
  | 1,3,3 => [1, 0, 4, 3]
  | 1,3,4 => [1, 0, 4, 3]
  | 1,4,2 => [1, 0, 4]
  | 1,4,3 => [1, 2, 3, 4]
  | 1,4,4 => [1, 2, 3, 4]
  | 2,0,2 => [2, 1, 0]
  | 2,0,3 => [2, 3, 4, 0]
  | 2,0,4 => [2, 3, 4, 0]
  | 2,1,1 => [2, 1]
  | 2,1,2 => [2, 1]
  | 2,1,4 => [2, 3, 4, 0, 1]
  | 2,1,5 => [2, 3, 4, 0, 1]
  | 2,2,1 => [2]
  | 2,3,1 => [2, 3]
  | 2,3,2 => [2, 3]
  | 2,3,4 => [2, 1, 0, 4, 3]
  | 2,3,5 => [2, 1, 0, 4, 3]
  | 2,4,2 => [2, 3, 4]
  | 2,4,3 => [2, 1, 0, 4]
  | 2,4,4 => [2, 1, 0, 4]
  | 3,0,2 => [3, 4, 0]
  | 3,0,3 => [3, 2, 1, 0]
  | 3,0,4 => [3, 2, 1, 0]
  | 3,1,2 => [3, 2, 1]
  | 3,1,3 => [3, 4, 0, 1]
  | 3,1,4 => [3, 4, 0, 1]
  | 3,2,1 => [3, 2]
  | 3,2,2 => [3, 2]
  | 3,2,4 => [3, 4, 0, 1, 2]
  | 3,2,5 => [3, 4, 0, 1, 2]
  | 3,3,1 => [3]
  | 3,4,1 => [3, 4]
  | 3,4,2 => [3, 4]
  | 3,4,4 => [3, 2, 1, 0, 4]
  | 3,4,5 => [3, 2, 1, 0, 4]
  | 4,0,1 => [4, 0]
  | 4,0,2 => [4, 0]
  | 4,0,4 => [4, 3, 2, 1, 0]
  | 4,0,5 => [4, 3, 2, 1, 0]
  | 4,1,2 => [4, 0, 1]
  | 4,1,3 => [4, 3, 2, 1]
  | 4,1,4 => [4, 3, 2, 1]
  | 4,2,2 => [4, 3, 2]
  | 4,2,3 => [4, 0, 1, 2]
  | 4,2,4 => [4, 0, 1, 2]
  | 4,3,1 => [4, 3]
  | 4,3,2 => [4, 3]
  | 4,3,4 => [4, 0, 1, 2, 3]
  | 4,3,5 => [4, 0, 1, 2, 3]
  | 4,4,1 => [4]

  | _,_,_ => []

theorem certificate (r s : Fin 5) (d : Fin 6) :
    conflict r s d.val=true →
      let R := walk r s d.val
      (0<d.val ∧ d.val≤R.length ∧ R.length≤d.val+1 ∧
       atIndex 0 R 0=r ∧ atIndex 0 R (R.length-1)=s ∧ Chain 0 R (adjacency edges)) := by
  revert r s d
  decide +kernel

theorem restrict : ∀ (r s : Fin 5) (d : Fin 16), conflict r s d.val=true → 0<d.val ∧ d.val<6 := by
  decide +kernel

theorem flip : ∀ (r s : Fin 5) (d : Fin 16), conflict r s d.val=conflict s r d.val := by
  decide +kernel

def cap (p i g : Nat) := if p=10 then 10 else if p=13 ∧ g=7 ∧ (i=0 ∨ i=6) then 15 else p-1+(if p=13 ∧ g=7 then 1 else 0)

def getPlan (k : Nat) : List Nat :=
  match k with
  | 0 => [0, 3, 5, 4, 2, 99, 99, 3, 2, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 3, 2, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 8, 7, 99, 99, 6, 8, 9, 7, 1, 99, 6, 8, 99, 99, 99, 99, 99, 99, 7, 7, 99, 99, 6, 8]
  | 1 => [99, 99, 3, 5, 99, 0, 3, 7, 5, 2, 99, 99, 5, 2, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 3, 2, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 8, 6, 99, 99, 4, 8, 9, 6, 1, 99, 4, 8, 99, 99, 99, 99, 99, 99, 6]
  | 2 => [8, 99, 99, 99, 99, 99, 99, 5, 3, 99, 0, 8, 9, 5, 3, 99, 99, 8, 5, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 4, 4, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 6, 4, 99, 99, 2, 6, 7, 4, 1, 99, 2, 6, 99, 99]
  | 3 => [8, 6, 99, 99, 7, 6, 99, 99, 99, 99, 99, 99, 7, 8, 99, 0, 7, 9, 8, 6, 99, 99, 8, 6, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 2, 4, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 2, 3, 99, 99, 2, 3, 5, 4, 1]
  | 4 => [0, 3, 5, 4, 2, 99, 99, 3, 2, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 3, 2, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 8, 7, 99, 99, 6, 8, 9, 7, 1, 99, 6, 8, 99, 99, 99, 99, 99, 99, 7, 7, 99, 99, 6, 8, 99, 99, 99, 99, 6]
  | 5 => [99, 99, 3, 4, 99, 0, 3, 6, 4, 2, 99, 99, 4, 2, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 3, 2, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 8, 7, 99, 99, 5, 8, 9, 7, 1, 99, 5, 8, 99, 99, 99, 99, 99, 99, 7, 7, 99, 99, 5, 8]
  | 6 => [8, 99, 99, 99, 99, 99, 99, 4, 2, 99, 0, 8, 9, 4, 2, 99, 99, 8, 4, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 7, 5, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 6, 5, 99, 99, 3, 6, 7, 5, 1, 99, 3, 6, 99, 99, 99, 99, 99, 99, 5]
  | 7 => [8, 4, 99, 99, 6, 4, 99, 99, 99, 99, 99, 99, 6, 8, 99, 0, 6, 9, 8, 4, 99, 99, 8, 4, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 3, 3, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 5, 3, 99, 99, 2, 5, 7, 3, 1, 99, 2, 5, 99, 99]
  | 8 => [7, 99, 99, 99, 99, 8, 6, 99, 99, 7, 6, 99, 99, 99, 99, 99, 99, 7, 8, 99, 0, 7, 9, 8, 6, 99, 99, 8, 6, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 2, 4, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 2, 3, 99, 99, 2, 3, 5, 4, 1]
  | 9 => [0, 3, 5, 4, 2, 99, 99, 3, 2, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 3, 2, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 9, 10, 99, 99, 6, 7, 9, 8, 1, 99, 7, 8, 99, 99, 99, 99, 99, 99, 6, 8, 99, 99, 6, 7, 99, 99, 99, 99, 8, 99, 6, 7, 99, 8]
  | 10 => [99, 99, 3, 4, 99, 0, 3, 5, 4, 2, 99, 99, 4, 2, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 3, 2, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 8, 7, 99, 99, 6, 8, 9, 7, 1, 99, 6, 8, 99, 99, 99, 99, 99, 99, 7, 7, 99, 99, 6, 8, 99, 99, 99, 99, 6]
  | 11 => [7, 99, 99, 99, 99, 99, 99, 3, 2, 99, 0, 7, 9, 3, 2, 99, 99, 7, 3, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 7, 8, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 6, 5, 99, 99, 4, 6, 8, 5, 1, 99, 4, 6, 99, 99, 99, 99, 99, 99, 5, 5, 99, 99, 4, 6]
  | 12 => [7, 3, 99, 99, 5, 3, 99, 99, 99, 99, 99, 99, 5, 7, 99, 0, 5, 9, 7, 3, 99, 99, 7, 3, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 8, 4, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 6, 4, 99, 99, 2, 6, 8, 4, 1, 99, 2, 6, 99, 99, 99, 99, 99, 99, 4]
  | 13 => [7, 99, 99, 99, 99, 8, 5, 99, 99, 7, 5, 99, 99, 99, 99, 99, 99, 7, 8, 99, 0, 7, 9, 8, 5, 99, 99, 8, 5, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 3, 3, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 4, 3, 99, 99, 2, 4, 6, 3, 1, 99, 2, 4, 99, 99]
  | 14 => [6, 99, 7, 8, 99, 6, 99, 99, 99, 99, 8, 6, 99, 99, 7, 7, 99, 99, 99, 99, 99, 99, 8, 6, 99, 0, 7, 8, 9, 6, 99, 99, 9, 10, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 2, 4, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 2, 3, 99, 99, 2, 3, 5, 4, 1]
  | 15 => [0, 4, 6, 5, 3, 99, 99, 4, 3, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 4, 3, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 11, 12, 99, 99, 11, 13, 14, 12, 1, 99, 10, 9, 99, 99, 99, 99, 99, 99, 7, 8, 99, 99, 7, 9, 99, 99, 99, 99, 9, 99, 7, 8, 99, 2, 7, 9, 10, 8, 2]
  | 16 => [99, 99, 3, 2, 99, 0, 3, 5, 4, 2, 99, 99, 4, 5, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 3, 4, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 9, 10, 99, 99, 6, 7, 9, 8, 1, 99, 7, 8, 99, 99, 99, 99, 99, 99, 6, 8, 99, 99, 6, 7, 99, 99, 99, 99, 8, 99, 6, 7, 99, 8]
  | 17 => [6, 99, 99, 99, 99, 99, 99, 3, 2, 99, 0, 6, 9, 3, 2, 99, 99, 6, 3, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 6, 8, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 7, 5, 99, 99, 4, 7, 8, 5, 1, 99, 4, 7, 99, 99, 99, 99, 99, 99, 5, 5, 99, 99, 4, 7, 99, 99, 99, 99, 4]
  | 18 => [6, 2, 99, 99, 4, 2, 99, 99, 99, 99, 99, 99, 4, 6, 99, 0, 4, 9, 6, 2, 99, 99, 6, 2, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 8, 8, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 7, 8, 99, 99, 3, 7, 8, 5, 1, 99, 3, 5, 99, 99, 99, 99, 99, 99, 7, 5, 99, 99, 3, 7]
  | 19 => [6, 99, 99, 99, 99, 8, 4, 99, 99, 6, 4, 99, 99, 99, 99, 99, 99, 6, 8, 99, 0, 6, 9, 8, 4, 99, 99, 8, 4, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 7, 3, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 5, 3, 99, 99, 2, 5, 7, 3, 1, 99, 2, 5, 99, 99, 99, 99, 99, 99, 3]
  | 20 => [6, 99, 7, 8, 99, 6, 99, 99, 99, 99, 8, 6, 99, 99, 7, 7, 99, 99, 99, 99, 99, 99, 8, 6, 99, 0, 7, 8, 9, 6, 99, 99, 9, 10, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 4, 3, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 4, 5, 99, 99, 2, 4, 5, 3, 1, 99, 2, 3, 99, 99]
  | 21 => [2, 7, 9, 10, 8, 2, 99, 7, 8, 99, 9, 99, 99, 99, 99, 9, 8, 99, 99, 7, 7, 99, 99, 99, 99, 99, 99, 10, 9, 99, 0, 12, 14, 13, 11, 99, 99, 12, 11, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 3, 5, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 3, 4, 99, 99, 3, 4, 6, 5, 1]
  | 22 => [0, 2, 4, 3, 5, 99, 99, 2, 3, 99, 4, 99, 99, 99, 99, 99, 3, 99, 99, 2, 99, 99, 99, 99, 99, 2, 99, 99, 4, 99, 99, 99, 99, 99, 11, 99, 9, 10, 99, 99, 8, 9, 6, 7, 1, 99, 8, 6, 99, 99, 99, 99, 99, 99, 7, 7, 99, 99, 8, 6, 99, 99, 99, 99, 8, 99, 6, 7, 99, 8]
  | 23 => [99, 99, 2, 3, 99, 0, 2, 5, 3, 4, 99, 99, 3, 5, 99, 2, 99, 99, 99, 99, 99, 3, 99, 99, 2, 99, 99, 99, 99, 99, 9, 99, 99, 4, 99, 99, 99, 99, 99, 9, 99, 8, 7, 99, 99, 8, 7, 9, 6, 1, 99, 7, 6, 99, 99, 99, 99, 99, 99, 8, 6, 99, 99, 8, 7, 99, 99, 99, 99, 6]
  | 24 => [7, 99, 99, 99, 99, 99, 99, 2, 3, 99, 0, 2, 7, 3, 9, 99, 99, 3, 7, 99, 2, 99, 99, 99, 99, 99, 3, 99, 99, 2, 99, 99, 99, 99, 99, 9, 99, 99, 8, 99, 99, 99, 99, 99, 4, 99, 6, 5, 99, 99, 6, 8, 5, 4, 1, 99, 5, 4, 99, 99, 99, 99, 99, 99, 6, 4, 99, 99, 6, 5]
  | 25 => [3, 7, 99, 99, 4, 4, 99, 99, 99, 99, 99, 99, 3, 7, 99, 0, 4, 9, 3, 7, 99, 99, 4, 3, 99, 7, 99, 99, 99, 99, 99, 5, 99, 99, 9, 99, 99, 99, 99, 99, 2, 99, 99, 5, 99, 99, 99, 99, 99, 2, 99, 8, 6, 99, 99, 5, 6, 8, 2, 1, 99, 6, 2, 99, 99, 99, 99, 99, 99, 8]
  | 26 => [6, 99, 99, 99, 99, 6, 8, 99, 99, 7, 7, 99, 99, 99, 99, 99, 99, 6, 8, 99, 0, 7, 9, 6, 8, 99, 99, 7, 9, 99, 8, 99, 99, 99, 99, 99, 3, 99, 99, 9, 99, 99, 99, 99, 99, 2, 99, 99, 3, 99, 99, 99, 99, 99, 2, 99, 5, 4, 99, 99, 3, 4, 5, 2, 1, 99, 4, 2, 99, 99]
  | 27 => [6, 99, 7, 8, 99, 6, 99, 99, 99, 99, 7, 8, 99, 99, 6, 8, 99, 99, 99, 99, 99, 99, 6, 7, 99, 0, 6, 9, 7, 8, 99, 99, 9, 10, 99, 11, 99, 99, 99, 99, 99, 5, 99, 99, 4, 99, 99, 99, 99, 99, 3, 99, 99, 2, 99, 99, 99, 99, 99, 3, 99, 4, 2, 99, 99, 4, 2, 5, 3, 1]
  | _ => []
def width (x : Fin 5) := if x=4 then 8 else 7
def path (x : Fin 5) := min (10+x.val) 13
def plan (x : Fin 5) (i : Nat) := getPlan ((([0,4,9,15,22] : List Nat)[x.val]?).getD 0+i)
def charge (R : List Nat) (a : Fin 5) {p : Nat} (j : Fin (p+1)) := (R[5*j.val+a.val]?).getD 99

def Valid (p i g : Nat) (R : List Nat) : Prop :=
  ∀ (a : Fin 5) (j : Fin (p+1)),
    conflict a 0 (gap j.val i)=false → conflict a 4 (gap j.val (i+g))=false →
    charge R a j<cap p i g ∧
    ∀ (b : Fin 5) (k : Fin (p+1)),charge R a j=charge R b k →
      (a=b ∧ j=k) ∨ conflict a b (gap j.val k.val)=true
instance (p i g : Nat) (R : List Nat) : Decidable (Valid p i g R) := by unfold Valid;infer_instance

def Ready (x : Fin 5) : Prop :=
  ∀ i : Fin (path x+1-width x),Valid (path x) i.val (width x) (plan x i.val)
instance (x : Fin 5) : Decidable (Ready x) := by unfold Ready;infer_instance

theorem ready (x : Fin 5) : Ready x := by
  fin_cases x <;> decide +kernel

theorem paid (p i g : Nat) (lo : 10≤p) (hi : p≤13)
    (shape : g=7 ∨ (p=13 ∧ g=8)) (fit : i+g≤p) : ∃ R,Valid p i g R := by
  have key : ∃ x : Fin 5,p=path x ∧ g=width x := by
    rcases shape with rfl|⟨rfl,rfl⟩
    · have options : p=10 ∨ p=11 ∨ p=12 ∨ p=13 := by omega
      rcases options with rfl|rfl|rfl|rfl
      · exact ⟨0,rfl,rfl⟩
      · exact ⟨1,rfl,rfl⟩
      · exact ⟨2,rfl,rfl⟩
      exact ⟨3,rfl,rfl⟩
    exact ⟨4,rfl,rfl⟩
  obtain ⟨x,rfl,rfl⟩ := key
  exact ⟨_,ready x ⟨i,by omega⟩⟩

theorem score {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 5) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (lo : 10≤p) (hi : p≤13)
    (i j : Fin (p+1)) (sep : i.val+7=j.val ∨ (p=13 ∧ i.val+8=j.val))
    (left : G.Adj (P.vertex i) (Q.vertex 0)) (right : G.Adj (Q.vertex 4) (P.vertex j))
    (chord : G.Adj (Q.vertex 0) (Q.vertex 4)) :
    (∑ r : Fin 5,contacts P (Q.vertex r))≤cap p i.val (j.val-i.val) := by
  classical
  have physical (a b : Fin 5) (h : adjacency edges a b) : G.Adj (Q.vertex a) (Q.vertex b) := by
    have first (a b : Fin 5) (e : (a,b)∈edges) : G.Adj (Q.vertex a) (Q.vertex b) := by
      simp [edges] at e
      rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact Q.step 0
      · exact Q.step 1
      · exact Q.step 2
      · exact Q.step 3
      exact chord.symm
    exact h.elim (first a b) (fun e=>(first b a e).symm)
  have ordered (r s : Fin 5) (x y : Fin (p+1)) (order : x.val<y.val)
      (hitX : G.Adj (Q.vertex r) (P.vertex x)) (hitY : G.Adj (Q.vertex s) (P.vertex y))
      (edge : conflict r s (y.val-x.val)=true) : False := by
    have ready := restrict r s ⟨y.val-x.val,by have := y.isLt;omega⟩ edge
    let d := y.val-x.val
    obtain ⟨low,small,high,first,last,chain⟩ := certificate r s ⟨d,ready.2⟩ edge
    let R := walk r s d
    let n := R.length-1
    have size : R.length=n+1 := by
      change 0<d at low
      change d≤R.length at small
      dsimp [n]
      omega
    obtain ⟨T,tags⟩ := carrier G Q.vertex Q.injective 0 R (adjacency edges) chain physical n size
    have clear (a : Fin (p+1)) (b : Fin (n+1)) : P.vertex a≠T.vertex b := by
      rw [tags]; exact apart a _
    have start : T.vertex ⟨0,by omega⟩=Q.vertex r := by rw [tags]; exact congrArg _ first
    have finish : T.vertex ⟨n,by omega⟩=Q.vertex s := by rw [tags]; exact congrArg _ last
    change d≤R.length at small
    change R.length≤d+1 at high
    exact standard (bridge_detour P T clear x y order
      (by dsimp [d] at small high;omega) (by dsimp [d] at small high;omega)
      (by rw [start];exact hitX.symm) (by rwa [finish]))
  have excluded (r s : Fin 5) (x y : Fin (p+1))
      (hitX : G.Adj (Q.vertex r) (P.vertex x)) (hitY : G.Adj (Q.vertex s) (P.vertex y)) :
      conflict r s (gap x.val y.val)=false := by
    by_contra! bad
    have edge : conflict r s (gap x.val y.val)=true := by simpa using bad
    have width : gap x.val y.val<16 := by unfold gap;have := x.isLt;have := y.isLt;omega
    have pos : 0<gap x.val y.val := (restrict _ _ ⟨_,width⟩ edge).1
    by_cases e : x.val<y.val
    · rw [show gap x.val y.val=y.val-x.val by unfold gap;omega] at edge
      exact ordered r s x y e hitX hitY edge
    have opposite : conflict s r (gap x.val y.val)=true := (flip r s ⟨_,width⟩).symm.trans edge
    rw [show gap x.val y.val=x.val-y.val by unfold gap;omega] at opposite
    unfold gap at pos
    exact ordered s r y x (by omega) hitY hitX opposite
  let g := j.val-i.val
  have meets : i.val+g=j.val := by unfold g; omega
  obtain ⟨R,verified⟩ := paid p i.val g lo hi (by omega) (by omega)
  let C := {a : Fin 5 × Fin (p+1) // G.Adj (Q.vertex a.1) (P.vertex a.2)}
  have first (a : C) := excluded _ _ _ _ a.property left.symm
  have last (a : C) : conflict a.val.1 4 (gap a.val.2.val (i.val+g))=false := by
    rw [meets];exact excluded _ _ _ _ a.property right
  let encode (a : C) : Fin (cap p i.val g) := ⟨charge R a.val.1 a.val.2,(verified _ _ (first a) (last a)).1⟩
  have once : Function.Injective encode := by
    intro a b same
    have eq : charge R a.val.1 a.val.2=charge R b.val.1 b.val.2 := congrArg Fin.val same
    rcases (verified _ _ (first a) (last a)).2 _ _ eq with ⟨row,col⟩|failure
    · exact Subtype.ext (Prod.ext row col)
    exact Bool.noConfusion ((excluded _ _ _ _ a.property b.property).symm.trans failure)
  let index : C ≃ (Σ r : Fin 5,{k : Fin (p+1) // G.Adj (Q.vertex r) (P.vertex k)}) :=
    ⟨fun a=>⟨a.val.1,⟨a.val.2,a.property⟩⟩,fun a=>⟨(a.1,a.2.val),a.2.property⟩,
     fun _=>rfl,fun _=>rfl⟩
  have cardRows := Fintype.card_congr index
  rw [Fintype.card_sigma] at cardRows
  change Fintype.card C=(∑ r : Fin 5,contacts P (Q.vertex r)) at cardRows
  have bound := Fintype.card_le_of_injective encode once
  rw [Fintype.card_fin,cardRows] at bound
  exact bound

#print axioms score
end Erdos556External.C16FourCycleBound
