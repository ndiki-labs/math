module
public meta import Lean.PrivateName
import all C8AnchorProfile

/-! Christian Hissibini, private. Check each anchored profile separately
and combine the checked rows through a small membership certificate. -/
namespace Erdos556External.C8AnchorProfile
open C8AnchorChord
set_option autoImplicit false

macro "rimDataForAnchor%" h:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C8RimCoverData h.getId))

structure Cell {m : Nat} (rows : List (Row m)) (limit : Nat) where
  profile : List (Fin m)
  records : List (Record m)
  checked : viable rows limit profile records

def Cells.erase {m : Nat} {rows : List (Row m)} {limit : Nat} (cells : List (Cell rows limit)) : Data m :=
  cells.map (fun cell=>(cell.profile,cell.records))

theorem cells_validate {m k limit : Nat} {rows : List (Row m)} (cells : List (Cell rows limit))
    (all : normalized m k ⊆ cells.map Cell.profile) :
    validate rows limit k (Cells.erase cells)=true := by
  apply List.all_eq_true.mpr
  intro profile mem
  obtain ⟨cell,known,rfl⟩ := List.mem_map.mp (all mem)
  apply List.any_eq_true.mpr
  refine ⟨(cell.profile,cell.records),List.mem_map.mpr ⟨cell,known,rfl⟩,?_⟩
  simp [cell.checked]

end Erdos556External.C8AnchorProfile
