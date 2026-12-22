module
import all C34FiveHeavyData
import all Erdos556External.FiniteBooleanRows

namespace Erdos556External.C34FiveHeavySearch
open Odd35LowPattern Odd34FanData
open Even20FanTree (Plan)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 10000000

def localBound (S : Shape 5) : Prop :=
  S.h≤2 ∧ 9+S.off.card<10+count S.b+count S.c ∧
  noCollision S.i S.j S.b=true ∧ noCollision S.i S.j S.c=true

def newBand (S : Shape 5) : Prop :=
  S.off.card≤count S.b+count S.c ∧
  noCollision S.i S.j S.b=true ∧ noCollision S.i S.j S.c=true

instance (S : Shape 5) : Decidable (newBand S) := by unfold newBand; infer_instance

private def tagCode (t : Option (Option (Core 5))) : Nat :=
  match t with
  | none => 0
  | some none => 1
  | some (some j) => 2+j.val

private def shapeCode (S : Shape 5) : Nat :=
  let on := (available (q:=5) S.h).zipIdx.foldl
    (fun total (e,i)=>if e∈S.off then total+2^i else total) 0
  (((S.h*6+S.i.val)*6+S.j.val)*256+on)*64+8*tagCode S.b+tagCode S.c

def choice (S : Shape 5) : Option (Plan 5) :=
  (C34FiveHeavyData.plans[C34FiveHeavyData.findCode (shapeCode S)-1]?)

def search (S : Shape 5) : Bool :=
  match choice S with
  | none => false
  | some plan => C34StrongFanTree.check (Odd29FanData.Bounds.fromShape S) plan

theorem result (S : Shape 5) (hit : search S=true) :
    ∃ plan : Plan 5,C34StrongFanTree.check (Odd29FanData.Bounds.fromShape S) plan=true := by
  unfold search at hit
  split at hit
  · contradiction
  exact ⟨_,hit⟩

def options (i j : Core 5) : List (Option (Option (Core 5))) :=
  ([none,some none]++((List.finRange (5+1)).map fun i=>some (some i))).filter (noCollision i j)

theorem selectable (i j : Core 5) (b : Option (Option (Core 5)))
    (passes : noCollision i j b=true) : b∈options i j := by
  apply List.mem_filter.mpr
  refine ⟨?_,passes⟩
  cases b with
  | none => exact List.mem_append_left _ (List.mem_cons_self)
  | some b =>
    cases b with
    | none => exact List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)
    | some k => exact List.mem_append_right _ (List.mem_map.mpr ⟨k,List.mem_finRange _,rfl⟩)

def rows (h n : Nat) : List (List (Edge 5)) := Odd35StockSets.enumerate n (available (q:=5) h)

def checkRow (h : Nat) (pair : Fin 3) (row : List (Edge 5)) : Bool :=
  let en := ends (q:=5) h pair
  let opts := options en.1 en.2
  opts.all fun b=>opts.all fun c=>
    let S : Shape 5 := ⟨h,row.toFinset,en.1,en.2,b,c⟩
    !decide (newBand S) || search S

def verify (h n : Nat) (pair : Fin 3) : Bool :=
  (List.range (rows h n).length).all fun i=> checkRow h pair ((rows h n)[i]?.getD [])

theorem checked (h n : Nat) (pair : Fin 3) (pass : verify h n pair=true)
    (row : List (Edge 5)) (member : row∈rows h n) : checkRow h pair row=true := by
  obtain ⟨i,atIndex⟩ := List.mem_iff_get.mp member
  have ready := List.all_eq_true.mp pass i.val (List.mem_range.mpr i.isLt)
  change checkRow h pair (((rows h n)[i.val]?).getD [])=true at ready
  have eq : (rows h n)[i.val]?=some row := List.getElem?_eq_some_iff.mpr ⟨i.isLt,atIndex⟩
  rwa [eq] at ready

end Erdos556External.C34FiveHeavySearch
