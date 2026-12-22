module
import all RamseyC9.BlockDecomposition
import Mathlib.Data.Nat.Find

/-! Christian Hissibini, private. A simple path whose ends lie on one
side of a cut-vertex split cannot leave that side. -/
namespace Erdos556External.C13BlockEarConfinement

open RamseyC9
set_option autoImplicit false

theorem confined {n length : Nat} {G : Graph n} {u v : Fin n}
    (P : G.SimplePath length u v) (side : Fin n→Prop) (joint : Fin n)
    (only : ∀ x y,side x → ¬side y → G.Adj x y → x=joint)
    (first : side u) (last : side v) : ∀ i,side (P.vertex i) := by
  classical
  by_contra denied
  have failure := not_forall.mp denied
  let outside (k : Nat) := ∃ i : Fin (length+1),i.val=k ∧ ¬side (P.vertex i)
  obtain ⟨bad,hbad⟩ := failure
  have possible : ∃ k,outside k := ⟨bad.val,bad,rfl,hbad⟩
  let start := Nat.find possible
  obtain ⟨a,atA,offA⟩ : outside start := Nat.find_spec possible
  have positive : 0<a.val := by
    by_contra zero
    have index : a=(⟨0,by omega⟩ : Fin (length+1)) := Fin.ext (by change a.val=0;omega)
    exact offA (by rw [index,P.first];exact first)
  let prev : Fin (length+1) := ⟨a.val-1,by have bound:=a.isLt;omega⟩
  have before : side (P.vertex prev) := by
    by_contra off
    have minimum := Nat.find_min' possible (show outside prev.val from ⟨prev,rfl,off⟩)
    change start≤a.val-1 at minimum
    omega
  let entering : Fin length := ⟨a.val-1,by have bound:=a.isLt;omega⟩
  have atPrev : entering.castSucc=prev := Fin.ext rfl
  have atSucc : entering.succ=a := Fin.ext (by change a.val-1+1=a.val;omega)
  have eIn := P.consecutive entering
  rw [atPrev,atSucc] at eIn
  have firstJoint := only _ _ before offA eIn
  let insideAfter (k : Nat) := ∃ i : Fin (length+1),i.val=k ∧ a.val<i.val ∧ side (P.vertex i)
  have possibleReturn : ∃ k,insideAfter k := by
    refine ⟨length,Fin.last length,rfl,?_,?_⟩
    · change a.val<length
      apply lt_of_le_of_ne (Nat.le_of_lt_succ a.isLt)
      intro endEq
      have index : a=Fin.last length := Fin.ext endEq
      exact offA (by rw [index,P.last];exact last)
    rw [P.last]
    exact last
  let finishIndex := Nat.find possibleReturn
  obtain ⟨b,atB,afterA,onB⟩ : insideAfter finishIndex := Nat.find_spec possibleReturn
  let prior : Fin (length+1) := ⟨b.val-1,by have bound:=b.isLt;omega⟩
  have offPrior : ¬side (P.vertex prior) := by
    intro located
    by_cases same : prior=a
    · exact offA (same ▸ located)
    have h : a.val<prior.val := by
      change a.val<b.val-1
      by_contra low
      exact same (Fin.ext (by change b.val-1=a.val;omega))
    have minimum := Nat.find_min' possibleReturn (show insideAfter prior.val from ⟨prior,rfl,h,located⟩)
    change finishIndex≤b.val-1 at minimum
    omega
  let exiting : Fin length := ⟨b.val-1,by have bound:=b.isLt;omega⟩
  have atPrior : exiting.castSucc=prior := Fin.ext rfl
  have atEnd : exiting.succ=b := Fin.ext (by change b.val-1+1=b.val;omega)
  have eOut := P.consecutive exiting
  rw [atPrior,atEnd] at eOut
  have secondJoint := only _ _ onB offPrior (G.symmetric eOut)
  have eq := congrArg Fin.val (P.injective (firstJoint.trans secondJoint.symm))
  change a.val-1=b.val at eq
  omega

#print axioms confined
end Erdos556External.C13BlockEarConfinement
