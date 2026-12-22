module
import all C13BipartiteLongPath

/-! Christian Hissibini, private. Recruit disjoint endpoint pairs of
actual terminal paths of lengths four or seven. -/
namespace Erdos556External.C13TerminalEndpointPairs

open RamseyC12 C12ShortCircumference
set_option autoImplicit false
set_option maxRecDepth 16384

private def pieces (m : Nat) : List (Nat×Nat) :=
  ((List.range (m/12)).flatMap fun i=>[(0,4),(5,9),(2,6),(7,11),(1,8),(3,10)].map
    (fun p : Nat×Nat=>(12*i+p.1,12*i+p.2))) ++
  ((if 10≤m%12 then [(0,4),(5,9),(2,6),(3,7),(1,8)]
    else (List.range (min 4 (m%12-4))).map (fun i=>(i,i+4))).map
    (fun p : Nat×Nat=>(12*(m/12)+p.1,12*(m/12)+p.2)))

def number (m : Nat) : Nat :=
  6*(m/12)+(if 10≤m%12 then 5 else min 4 (m%12-4))

private theorem pieces_check : ∀ m : Fin 50,
    (pieces m.val).length=number m.val ∧
    ((pieces m.val).flatMap fun p=>[p.1,p.2]).Nodup ∧
    ∀ p∈pieces m.val,p.1<m.val ∧ p.2<m.val ∧ (p.2=p.1+4 ∨ p.2=p.1+7) := by decide +kernel

private def read (n : Nat) (i : Fin (number n)) : Nat×Nat :=
  (pieces n).getD i.val (0,0)

private theorem endpoint_check : ∀ m : Fin 50,
    Function.Injective (Sum.elim (fun i=> (read m.val i).1) (fun i=> (read m.val i).2)) := by decide +kernel

structure Pairs {m : Nat} (H : RamseyC9.Graph m) (count : Nat) where
  left : Fin count→Fin m
  right : Fin count→Fin m
  endpoint_injective : Function.Injective (Sum.elim left right)
  paths : ∀ i,Nonempty (H.SimplePath 4 (left i) (right i)) ∨
    Nonempty (H.SimplePath 7 (left i) (right i))

theorem recruit {m : Nat} (H : Graph m) (part : Fin m→Bool) (d : Nat)
    (proper : ∀ x y,(relation H).Adj x y→part x≠part y)
    (dense : d*m<H.edgeCount) (fits : 2*d+2≤49) :
    Nonempty (Pairs (relation H) (number (2*d+2))) := by
  obtain ⟨P,size,once,adjacent⟩ := C13BipartiteLongPath.recruit H part d proper dense
  let pLen := 2*d+2
  let slots := pieces pLen
  have check := pieces_check (⟨pLen,by omega⟩ : Fin 50)
  change slots.length=number pLen ∧ ((slots.flatMap fun p=>[p.1,p.2])).Nodup ∧
    ∀ p∈slots,p.1<pLen ∧ p.2<pLen ∧ (p.2=p.1+4 ∨ p.2=p.1+7) at check
  obtain ⟨length,_,bounds⟩ := check
  let labelAt (i : Fin pLen) := P[i.val]'(by rw [size];exact i.isLt)
  have once' : Function.Injective labelAt := fun _ _ eq=>Fin.ext (once.eq_of_getElem_eq _ _ eq)
  let slot := read pLen
  have present (i : Fin (number pLen)) : slot i∈slots := by
    have fit : i.val<slots.length := by rw [length];exact i.isLt
    change slots.getD i.val (0,0)∈slots
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem fit,Option.getD_some]
    exact List.getElem_mem _
  let left (i : Fin (number pLen)) : Fin pLen := ⟨(slot i).1,(bounds _ (present i)).1⟩
  let right (i : Fin (number pLen)) : Fin pLen := ⟨(slot i).2,(bounds _ (present i)).2.1⟩
  have endpointSafe : Function.Injective (Sum.elim left right) := by
    intro x y eq
    have h := endpoint_check (⟨pLen,by omega⟩ : Fin 50)
    apply h
    cases x <;> cases y <;> exact congrArg Fin.val eq
  have atSafe : Function.Injective (Sum.elim (labelAt ∘ left) (labelAt ∘ right)) := by
    intro x y eq
    apply endpointSafe
    apply once'
    cases x <;> cases y <;> exact eq
  refine ⟨⟨labelAt ∘ left,labelAt ∘ right,atSafe,?_⟩⟩
  intro i
  have path (l : Nat) (gap : (slot i).2=(slot i).1+l) :
      Nonempty ((relation H).SimplePath l (labelAt (left i)) (labelAt (right i))) := by
    have fit := (bounds _ (present i)).2.1
    let atStep (j : Fin (l+1)) : Fin pLen := ⟨(slot i).1+j.val,by have := j.isLt;omega⟩
    refine ⟨⟨labelAt ∘ atStep,once'.comp ?_,?_,?_,?_⟩⟩
    · intro a b equal
      have h := congrArg Fin.val equal
      change (slot i).1+a.val=(slot i).1+b.val at h
      exact Fin.ext (by omega)
    · rfl
    · exact congrArg labelAt (Fin.ext (by change (slot i).1+l=(slot i).2; exact gap.symm))
    · intro j
      exact List.isChain_iff_getElem.mp adjacent ((slot i).1+j.val) (by have := j.isLt;omega)
  exact ((bounds _ (present i)).2.2).imp (path 4) (path 7)

#print axioms recruit
end Erdos556External.C13TerminalEndpointPairs
