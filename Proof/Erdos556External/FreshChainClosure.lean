module
import all RamseyC9.KopylovNine
import all Erdos556External.ExteriorBlockReduction

/-! Private #556, Christian Hissibini. Shared KR4.4 profile consumer:
adjoin an actual injective fresh chain to a simple path and close it.
One constructor covers the various exact connector lengths. Candidate.
-/
namespace Erdos556External.FreshChainClosure
open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false

theorem cycle_by_adjoining_fresh_chain {N d t : Nat} (G : Graph N) {a b : Fin N}
    (P : G.SimplePath d a b) (pathPositive : 1≤d) (chainPositive : 1≤t)
    (chain : Fin t → Fin N) (chainDistinct : Function.Injective chain)
    (outside : ∀ i j,chain i≠P.vertex j)
    (first : G.Adj b (chain ⟨0,by omega⟩))
    (consecutive : ∀ i : Fin (t-1),G.Adj (chain ⟨i.val,by have := i.isLt;omega⟩)
      (chain ⟨i.val+1,by have := i.isLt;omega⟩))
    (last : G.Adj (chain ⟨t-1,by omega⟩) a) : ContainsExact G (d+t+1) := by
  let vertices : Fin (d+t+1) → Fin N := fun i =>
    if before : i.val<d+1 then P.vertex ⟨i.val,before⟩
    else chain ⟨i.val-(d+1),by have := i.isLt;omega⟩
  have oldPart (i : Fin (d+t+1)) (before : i.val<d+1) :
      vertices i=P.vertex ⟨i.val,before⟩ := dite_eq_left before
  have newPart (i : Fin (d+t+1)) (after : d+1≤i.val) :
      vertices i=chain ⟨i.val-(d+1),by have := i.isLt;omega⟩ := dite_eq_right (by omega)
  refine ⟨vertices,?_,?_⟩
  · intro i j equal
    by_cases beforeI : i.val<d+1
    · by_cases beforeJ : j.val<d+1
      · rw [oldPart i beforeI,oldPart j beforeJ] at equal
        exact Fin.ext (congrArg (fun k : Fin (d+1) => k.val) (P.injective equal))
      · rw [oldPart i beforeI,newPart j (by omega)] at equal
        exact False.elim (outside _ _ equal.symm)
    · by_cases beforeJ : j.val<d+1
      · rw [newPart i (by omega),oldPart j beforeJ] at equal
        exact False.elim (outside _ _ equal)
      · rw [newPart i (by omega),newPart j (by omega)] at equal
        have values := congrArg (fun k : Fin t => k.val) (chainDistinct equal)
        change i.val-(d+1)=j.val-(d+1) at values
        exact Fin.ext (show i.val=j.val by omega)
  · intro i
    have bound := i.isLt
    by_cases close : i.val+1=d+t+1
    · have nextValue : (Erdos556.next i).val=0 := by
        change (i.val+1)%(d+t+1)=0
        rw [close,Nat.mod_self]
      rw [newPart i (by omega),oldPart (Erdos556.next i) (by omega)]
      have chainIndex : (⟨i.val-(d+1),by omega⟩ : Fin t)=⟨t-1,by omega⟩ :=
        Fin.ext (show i.val-(d+1)=t-1 by omega)
      have pathIndex : (⟨(Erdos556.next i).val,by omega⟩ : Fin (d+1))=⟨0,by omega⟩ := Fin.ext nextValue
      rw [chainIndex,pathIndex,P.first]
      exact last
    · have nextValue : (Erdos556.next i).val=i.val+1 := Nat.mod_eq_of_lt (by omega)
      by_cases interior : i.val<d
      · rw [oldPart i (by omega),oldPart (Erdos556.next i) (by omega)]
        let j : Fin d := ⟨i.val,interior⟩
        have nextIndex : (⟨(Erdos556.next i).val,by omega⟩ : Fin (d+1))=j.succ := Fin.ext nextValue
        rw [nextIndex]
        exact P.consecutive j
      · by_cases boundary : i.val=d
        · rw [oldPart i (by omega),newPart (Erdos556.next i) (by omega)]
          have oldIndex : (⟨i.val,by omega⟩ : Fin (d+1))=Fin.last d := Fin.ext boundary
          have newIndex : (⟨(Erdos556.next i).val-(d+1),by omega⟩ : Fin t)=⟨0,by omega⟩ :=
            Fin.ext (show (Erdos556.next i).val-(d+1)=0 by omega)
          rw [oldIndex,newIndex,P.last]
          exact first
        · rw [newPart i (by omega),newPart (Erdos556.next i) (by omega)]
          let j : Fin (t-1) := ⟨i.val-(d+1),by omega⟩
          have nextIndex : (⟨(Erdos556.next i).val-(d+1),by omega⟩ : Fin t)=⟨j.val+1,by have := j.isLt;omega⟩ :=
            Fin.ext (show (Erdos556.next i).val-(d+1)=j.val+1 by dsimp [j];omega)
          rw [nextIndex]
          exact consecutive j

#check cycle_by_adjoining_fresh_chain
end Erdos556External.FreshChainClosure
