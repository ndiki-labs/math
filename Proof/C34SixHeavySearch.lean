module
import all C34SixHeavyData
import all Odd33SixFanCatalogue
import all Erdos556External.FiniteBooleanRows

namespace Erdos556External.C34SixHeavySearch
open Odd35LowPattern Odd34FanData
open Even20FanTree (Plan)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 10000000

def localBound (S : Shape 6) : Prop :=
  (S.h=0 ∨ S.h=1) ∧ 10+S.off.card<12+count S.b+count S.c ∧
  noCollision S.i S.j S.b=true ∧ noCollision S.i S.j S.c=true ∧ Odd33SixFanCertificate.oddGuard S

def newBand (S : Shape 6) : Prop :=
  S.off.card≤count S.b+count S.c+1 ∧
  noCollision S.i S.j S.b=true ∧ noCollision S.i S.j S.c=true ∧ Odd33SixFanCertificate.oddGuard S

instance (S : Shape 6) : Decidable (newBand S) := by unfold newBand; infer_instance

private def tagCode (t : Option (Option (Core 6))) : Nat :=
  match t with
  | none => 0
  | some none => 1
  | some (some j) => 2+j.val

private def shapeCode (S : Shape 6) : Nat :=
  let on := (available (q:=6) S.h).zipIdx.foldl
    (fun total (e,i)=>if e∈S.off then total+2^i else total) 0
  (((S.h*7+S.i.val)*7+S.j.val)*256+on)*81+9*tagCode S.b+tagCode S.c

def choice (S : Shape 6) : Option (Plan 6) :=
  (C34SixHeavyData.plans[C34SixHeavyData.findCode (shapeCode S)-1]?)

def search (S : Shape 6) : Bool :=
  match choice S with
  | none => false
  | some plan => C34StrongFanTree.check (Odd29FanData.Bounds.fromShape S) plan

theorem result (S : Shape 6) (hit : search S=true) :
    ∃ plan : Plan 6,C34StrongFanTree.check (Odd29FanData.Bounds.fromShape S) plan=true := by
  unfold search at hit
  split at hit
  · contradiction
  exact ⟨_,hit⟩

def options (i j : Core 6) : List (Option (Option (Core 6))) :=
  Odd33SixFanCertificate.options i j

def rows (h n : Nat) : List (List (Edge 6)) := Odd35StockSets.enumerate n (available (q:=6) h)

def checkRow (h : Nat) (pair : Fin 3) (row : List (Edge 6)) : Bool :=
  let en := ends (q:=6) h pair
  let opts := options en.1 en.2
  opts.all fun b=>opts.all fun c=>
    let S : Shape 6 := ⟨h,row.toFinset,en.1,en.2,b,c⟩
    !decide (newBand S) || search S

def verify (h n : Nat) (pair : Fin 3) : Bool :=
  (List.range (rows h n).length).all fun i=> checkRow h pair ((rows h n)[i]?.getD [])

theorem checked (h n : Nat) (pair : Fin 3) (pass : verify h n pair=true)
    (row : List (Edge 6)) (member : row∈rows h n) : checkRow h pair row=true := by
  obtain ⟨i,atIndex⟩ := List.mem_iff_get.mp member
  have ready := List.all_eq_true.mp pass i.val (List.mem_range.mpr i.isLt)
  change checkRow h pair (((rows h n)[i.val]?).getD [])=true at ready
  have eq : (rows h n)[i.val]?=some row := List.getElem?_eq_some_iff.mpr ⟨i.isLt,atIndex⟩
  rwa [eq] at ready

end Erdos556External.C34SixHeavySearch
