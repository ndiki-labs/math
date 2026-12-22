module
import all C32Q3FanExecute

namespace Erdos556External.C32Q3FanSeal

open Odd29ContactRoutes Odd31ThreeFanData C32Q3FanPayment C32Q3Tiles
set_option autoImplicit false

deriving instance DecidableEq for Tile

def Basic (E : Edges) (S : Roads 6) (columns left cap : Nat) (ordinary : Bool)
    (cells : List Cell) : Prop :=
  let tiles := cells.map Cell.tile
  columns≤(tiles.map Tile.width).sum ∧ (tiles.map Tile.quota).sum≤cap ∧
  ∀ i : Fin cells.length,
      (ordinary=true → cells[i].marks=[]) ∧
      ∀ m∈cells[i].marks,markChecked E S left (Cell.before cells i.val) m

instance (E : Edges) (S : Roads 6) (columns left cap : Nat) (ordinary : Bool)
    (cells : List Cell) : Decidable (Basic E S columns left cap ordinary cells) := by
  unfold Basic
  infer_instance

def ShapeOK (S : Roads 6) (forms : List Tile) : Prop :=
  ∀ t : Fin forms.length,S.Valid forms[t].width ∧ checked S forms[t]=true

instance (S : Roads 6) (forms : List Tile) : Decidable (ShapeOK S forms) := by
  unfold ShapeOK
  infer_instance

def HasForms (cells : List Cell) (forms : List Tile) : Prop :=
  ∀ i : Fin cells.length, cells[i].tile∈forms

instance (cells : List Cell) (forms : List Tile) : Decidable (HasForms cells forms) := by
  unfold HasForms
  infer_instance

theorem assemble {E : Edges} {S : Roads 6} {columns left cap : Nat} {ordinary : Bool}
    {cells : List Cell} {forms : List Tile} (basic : Basic E S columns left cap ordinary cells)
    (small : ShapeOK S forms) (included : HasForms cells forms) :
    tilesChecked E S columns left cap ordinary cells := by
  obtain ⟨width,quota,individual⟩ := basic
  refine ⟨width,quota,?_⟩
  intro i
  obtain ⟨t,h⟩ := List.mem_iff_get.mp (included i)
  have found := small t
  rw [show forms[t]=cells[i].tile from h] at found
  exact ⟨found.1,found.2,(individual i).1,(individual i).2⟩

end Erdos556External.C32Q3FanSeal
