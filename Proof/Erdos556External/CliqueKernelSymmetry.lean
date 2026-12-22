module
import all Erdos556External.CliqueKernelPreparation

/-! Private #556, Christian Hissibini.
Exact exchange of the two physical sides, their forests, retained
exterior and red pools. Necessary to orient the actually larger group
without recruiting a second unrelated pair of forests.
-/
namespace Erdos556External.CliqueKernelReserves
open Erdos556
set_option autoImplicit false

def Pair.swap {N m : Nat} {colour : EdgeColouring N} {blue : Fin 3}
    {A B : List (Fin N)} (P : Pair (m:=m) colour blue A B) : Pair (m:=m) colour blue B A where
  eligible := P.eligible
  eligibleExact := by
    intro v
    rw [P.eligibleExact]
    constructor <;> intro h <;> exact ⟨h.2,h.1⟩
  jA := P.jB
  jB := P.jA
  forestA := P.forestB
  forestB := P.forestA
  left := P.right
  right := P.left
  leftND := P.rightND
  rightND := P.leftND
  leftInside := P.rightInside
  rightInside := P.leftInside
  leftOrder := P.rightOrder
  rightOrder := P.leftOrder
  leftStock := P.rightStock
  rightStock := P.leftStock
  representativesApart := fun x hx y hy => (P.representativesApart y hy x hx).symm
  coreWitnessBudget := by have bound := P.coreWitnessBudget;omega
  remaining := P.remaining
  remainingND := P.remainingND
  remainingOrder := P.remainingOrder
  remainingOutside := fun v hv => ⟨(P.remainingOutside v hv).2,(P.remainingOutside v hv).1⟩
  remainingFresh := fun v hv => ⟨(P.remainingFresh v hv).2,(P.remainingFresh v hv).1⟩
  leftBlue := P.rightBlue
  rightBlue := P.leftBlue
end Erdos556External.CliqueKernelReserves

namespace Erdos556External.CliqueKernelPreparation
open Erdos556
set_option autoImplicit false

def Prepared.swap {N m : Nat} {colour : EdgeColouring N} {red green blue : Fin 3}
    {A B : List (Fin N)} (P : Prepared (m:=m) colour red green blue A B) :
    Prepared (m:=m) colour red green blue B A where
  reserves := P.reserves.swap
  X := P.Y
  Y := P.X
  partitionND := by
    have data := List.nodup_append.mp P.partitionND
    exact List.nodup_append.mpr ⟨data.2.1,data.1,fun y hy x hx => (data.2.2 x hx y hy).symm⟩
  xInside := P.yInside
  yInside := P.xInside
  covers := by
    intro v
    constructor
    · intro hv
      rcases List.mem_append.mp ((P.covers v).mp hv) with hx|hy
      · exact List.mem_append_right _ hx
      · exact List.mem_append_left _ hy
    · intro hv
      apply (P.covers v).mpr
      rcases List.mem_append.mp hv with hy|hx
      · exact List.mem_append_right _ hy
      · exact List.mem_append_left _ hx
  order := by have size := P.order;omega
  large := P.large.elim (fun h => Or.inr h) (fun h => Or.inl h)
  noGreenX := P.noGreenY
  noGreenY := P.noGreenX
  commonX := P.commonY
  commonY := P.commonX
  weakRight := P.weakLeft
  weakLeft := P.weakRight

#print axioms Erdos556External.CliqueKernelPreparation.Prepared.swap
end Erdos556External.CliqueKernelPreparation
