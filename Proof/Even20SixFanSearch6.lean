module
import all Even20SixFanBorders
import all Odd29SixDirects9
import all Odd29SixPayments9
import all Odd29SixPaired9
import all Odd29SixFanIndex9
import all Odd33SixFanCatalogue
import all Erdos556External.FiniteBooleanRows

namespace Erdos556External.Even20SixFan6
open Odd35LowPattern Odd34FanData Odd29FanRule Odd29FanPairedRule
open Odd29SixFan9 (directs directsValid payments paymentsValid paired pairedValid findCode)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 10000000

def localBound (S : Shape 6) : Prop :=
  (S.h=0 ∨ S.h=1) ∧ 11+S.off.card<12+count S.b+count S.c ∧
  noCollision S.i S.j S.b=true ∧ noCollision S.i S.j S.c=true ∧ Odd33SixFanCertificate.oddGuard S

def newBand (S : Shape 6) : Prop :=
  S.off.card=count S.b+count S.c ∧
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

private def checkKey (S : Odd29FanData.Bounds 6) (key : Nat) : Bool :=
  if key=0 then false
  else if key≤directs.length then
    match directs[key-1]? with
    | some D => decide (fits S D.need)
    | none => false
  else if key≤directs.length+payments.length then
    match payments[key-directs.length-1]? with
    | some D => decide (D.usable S)
    | none => false
  else
    match paired[key-directs.length-payments.length-1]? with
    | some D => decide (D.usable S ∧
        Odd29FanData.capQ S D.plan+Odd29FanData.capExt S D.plan 0+Odd29FanData.capExt S D.plan 1≤10)
    | none => false

def search (S : Shape 6) : Bool :=
  decide (S=Even20SixFanBorders.shape0 ∨ S=Even20SixFanBorders.shape1 ∨ S=Even20SixFanBorders.shape2) ||
    checkKey (Odd29FanData.Bounds.fromShape S) (findCode (shapeCode S))

def Outcome (S : Odd29FanData.Bounds 6) : Prop :=
  (∃ route,Odd29FanData.certBounds S route) ∨
    (∃ W : Cover 6,Even20FanBounds.Valid S W ∧ Even20FanBounds.Tight S W) ∨
    (∃ W : Cover 6,∃ x y : Label 6,Odd29FanPaired.Valid S W x y ∧
      Odd29FanData.capQ S W+Odd29FanData.capExt S W 0+Odd29FanData.capExt S W 1≤10) ∨
    ∃ plan : Even20FanTree.Plan 6,Even20FanTree.check S plan=true

private theorem tighten (S : Odd29FanData.Bounds 6) (W : Cover 6) (h : Odd29FanData.Valid S W) :
    Even20FanBounds.Valid S W ∧ Even20FanBounds.Tight S W := by
  obtain ⟨rows,inside,chain,shares,absent,cost⟩ := h
  refine ⟨⟨rows,inside,chain,shares,absent,?_⟩,?_⟩
  · rcases cost with five|⟨four,cost⟩
    · exact Or.inl five
    exact Or.inr ⟨four,cost.trans (by decide)⟩
  intro len
  rcases cost with ⟨five,_⟩|⟨_,bound⟩
  · omega
  exact Or.inr bound

private theorem resultKey (S : Odd29FanData.Bounds 6) (key : Nat) (hit : checkKey S key=true) : Outcome S := by
  unfold checkKey at hit
  by_cases nonzero : key=0
  · rw [if_pos nonzero] at hit
    contradiction
  rw [if_neg nonzero] at hit
  by_cases direct : key≤directs.length
  · rw [if_pos direct] at hit
    cases eq : directs[key-1]? with
    | none => rw [eq] at hit; contradiction
    | some D =>
      rw [eq] at hit
      have listed := List.mem_of_getElem? eq
      exact Or.inl ⟨D.route,D.realize S (of_decide_eq_true (List.all_eq_true.mp directsValid _ listed))
        (of_decide_eq_true hit)⟩
  rw [if_neg direct] at hit
  by_cases paid : key≤directs.length+payments.length
  · rw [if_pos paid] at hit
    cases eq : payments[key-directs.length-1]? with
    | none => rw [eq] at hit; contradiction
    | some D =>
      rw [eq] at hit
      have listed := List.mem_of_getElem? eq
      exact Or.inr (Or.inl ⟨D.plan,tighten S D.plan (D.realize S (of_decide_eq_true (List.all_eq_true.mp paymentsValid _ listed))
        (of_decide_eq_true hit))⟩)
  rw [if_neg paid] at hit
  cases eq : paired[key-directs.length-payments.length-1]? with
  | none => rw [eq] at hit; contradiction
  | some D =>
    rw [eq] at hit
    have listed := List.mem_of_getElem? eq
    have sharp := of_decide_eq_true hit
    exact Or.inr (Or.inr (Or.inl ⟨D.plan,D.first,D.second,D.realize S
      (of_decide_eq_true (List.all_eq_true.mp pairedValid _ listed)) sharp.1,sharp.2⟩))

theorem result (S : Shape 6) (hit : search S=true) : Outcome (Odd29FanData.Bounds.fromShape S) := by
  rcases Bool.or_eq_true_iff.mp hit with border|previous
  · rcases of_decide_eq_true border with rfl|rfl|rfl
    · exact Or.inr (Or.inr (Or.inr ⟨Even20SixFanBorders.plan0,Even20SixFanBorders.checked0⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨Even20SixFanBorders.plan1,Even20SixFanBorders.checked1⟩))
    exact Or.inr (Or.inr (Or.inr ⟨Even20SixFanBorders.plan2,Even20SixFanBorders.checked2⟩))
  exact resultKey _ _ previous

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

end Erdos556External.Even20SixFan6
