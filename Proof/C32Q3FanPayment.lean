module
import all C32Q3Tiles
import all C36ThreeFanData

namespace Erdos556External.C32Q3FanPayment

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Odd35LocalRoute
open Odd29ContactRoutes Odd34FanData Odd31ThreeFanData C36ThreeFanData C32Q3Tiles
open PathDoubleSweep (contacts)
open scoped Classical BigOperators
set_option autoImplicit false
universe u

structure Mark where
  row : Fin 4
  position : Nat
  right : Bool
  path : List (Fin 6)

structure Cell where
  width : Nat
  quota : Nat
  marks : List Mark := []

def Cell.tile (c : Cell) : Tile :=
  ⟨c.width,c.quota,c.marks.map (fun m=>(m.row,m.position))⟩

def Cell.before (cells : List Cell) (i : Nat) : Nat :=
  start (cells.map Cell.tile) i

def Mark.anchor (m : Mark) : Fin 6 := if m.right then 3 else 0
def Mark.column (m : Mark) (left : Nat) : Nat := left + (if m.right then 8 else 0)

def walkChecked (E : Edges) (x y : Fin 6) (gap : Nat) (path : List (Fin 6)) : Prop :=
  0 < gap ∧ gap≤path.length ∧ path.length≤gap+1 ∧
  atIndex x path 0=x ∧ atIndex x path (path.length-1)=y ∧ Chain x path (link E)

instance (E : Edges) (x y : Fin 6) (gap : Nat) (path : List (Fin 6)) :
    Decidable (walkChecked E x y gap path) := by
  unfold walkChecked
  infer_instance

def markChecked (E : Edges) (S : Roads 6) (left base : Nat) (m : Mark) : Prop :=
  let a := base+m.position
  let b := m.column left
  if a < b then walkChecked E (S.rows m.row) m.anchor (b-a) m.path
  else walkChecked E m.anchor (S.rows m.row) (a-b) m.path

instance (E : Edges) (S : Roads 6) (left base : Nat) (m : Mark) :
    Decidable (markChecked E S left base m) := by
  unfold markChecked
  infer_instance

set_option maxHeartbeats 0 in
def tilesChecked (E : Edges) (S : Roads 6) (columns left cap : Nat) (ordinary : Bool)
    (cells : List Cell) : Prop :=
  let tiles := cells.map Cell.tile
  columns≤(tiles.map Tile.width).sum ∧ (tiles.map Tile.quota).sum≤cap ∧
  ∀ i : Fin cells.length,
    S.Valid cells[i].width ∧ checked S cells[i].tile=true ∧
      (ordinary=true → cells[i].marks=[]) ∧
      ∀ m∈cells[i].marks,markChecked E S left (Cell.before cells i.val) m

instance (E : Edges) (S : Roads 6) (columns left cap : Nat) (ordinary : Bool)
    (cells : List Cell) : Decidable (tilesChecked E S columns left cap ordinary cells) := by
  unfold tilesChecked
  infer_instance

private theorem blocked_by {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (label : Fin 6→V)
    (once : Function.Injective label) (away : ∀ i a,P.vertex i≠label a)
    (absent : ¬Extends P) (E : Edges) (physical : ∀ a b,link E a b→G.Adj (label a) (label b))
    (i j : Fin (p+1)) (x y : Fin 6) (path : List (Fin 6))
    (good : walkChecked E x y (j.val-i.val) path)
    (first : G.Adj (label x) (P.vertex i)) (last : G.Adj (label y) (P.vertex j)) : False := by
  obtain ⟨positive,lower,upper,head,tail,chain⟩ := good
  let n := path.length-1
  have size : path.length=n+1 := by dsimp [n];omega
  obtain ⟨T,atT⟩ := carrier G label once x path (link E) chain physical n size
  have fromT : T.vertex ⟨0,by omega⟩=label x := by rw [atT,head]
  have toT : T.vertex ⟨n,by omega⟩=label y := by rw [atT];exact congrArg label tail
  have apart (a : Fin (p+1)) (b : Fin (n+1)) : P.vertex a≠T.vertex b := by rw [atT];exact away a _
  exact absent (bridge_detour P T apart i j (by omega) (by dsimp [n];omega) (by dsimp [n];omega)
    (fromT.symm ▸ first.symm) (toT.symm ▸ last))

set_option maxHeartbeats 0 in
theorem use_table {V : Type u} {p left cap : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (label : Fin 6→V) (once : Function.Injective label)
    (away : ∀ i a,P.vertex i≠label a) (absent : ¬Extends P) (E : Edges)
    (physical : ∀ a b,link E a b→G.Adj (label a) (label b))
    (S : Roads 6) (sub : ∀ a b,adjacency S.edges a b→link E a b)
    (ordinary : Bool) (cells : List Cell)
    (valid : tilesChecked E S (p+1) left cap ordinary cells)
    (anchored : ordinary=false → ∃ i j : Fin (p+1),i.val=left ∧ j.val=left+8 ∧
      G.Adj (label 0) (P.vertex i) ∧ G.Adj (label 3) (P.vertex j)) :
    (∑ r : Fin 4,contacts P (label (S.rows r)))≤cap := by
  classical
  let tiles := cells.map Cell.tile
  obtain ⟨cover,cost,checks⟩ := valid
  apply le_trans (C32Q3Tiles.count G P (label ∘ S.rows) tiles cover ?_) cost
  intro i
  let t : Fin cells.length := ⟨i.val,by simpa [tiles] using i.isLt⟩
  have tile : tiles[i]=cells[t].tile := by simp [tiles,t]
  have here : start tiles i.val=Cell.before cells t.val := rfl
  rw [tile,here]
  apply C32Q3Tiles.local_bound G P S label once away
    (fun a b fact=>physical a b (sub a b fact)) absent _ _ (checks t).1 (checks t).2.1
  intro r column lower _ bad hit
  obtain ⟨m,hm,same⟩ := List.mem_map.mp bad
  have row : m.row=r := congrArg Prod.fst same
  have pos : m.position=column.val-Cell.before cells t.val := congrArg Prod.snd same
  have whereIs : column.val=Cell.before cells t.val+m.position := by omega
  have normal : ordinary=false := by
    cases h : ordinary <;> simp only [h] at *
    exfalso
    have empt := (checks t).2.2.1 True.intro
    rw [empt] at hm
    cases hm
  obtain ⟨i,j,leftI,rightJ,hitI,hitJ⟩ := anchored normal
  let atM := if m.right then j else i
  have indexM : atM.val=m.column left := by
    cases h : m.right <;> simp [atM,Mark.column,h,leftI,rightJ]
  have edgeM : G.Adj (label m.anchor) (P.vertex atM) := by
    cases h : m.right
    · simpa [atM,Mark.anchor,h] using hitI
    simpa [atM,Mark.anchor,h] using hitJ
  have certificate := (checks t).2.2.2 m hm
  unfold markChecked at certificate
  dsimp only at certificate
  rw [←whereIs,←indexM,row] at certificate
  split at certificate
  · exact blocked_by G P label once away absent E physical column atM _ _ _ certificate hit edgeM
  exact blocked_by G P label once away absent E physical atM column _ _ _ certificate edgeM hit

end Erdos556External.C32Q3FanPayment
