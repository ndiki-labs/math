module
import all Erdos556External.ExactLongDetours

namespace Erdos556External.Odd36FiveThreeOrder
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

private def base (right : Fin 3) : Nat := right.val
private def firstCenter (right : Fin 3) (rotated : Bool) : Fin 6 :=
  ⟨base right+(if rotated then 2 else 1),by have h:=right.isLt; unfold base; cases rotated <;> simp <;> omega⟩
private def secondCenter (right : Fin 3) (rotated : Bool) : Fin 6 :=
  ⟨base right+(if rotated then 1 else 2),by have h:=right.isLt; unfold base; cases rotated <;> simp <;> omega⟩
private def leftAttach (right : Fin 3) (pair : Fin 3) : Fin 6 :=
  ⟨base right+(if pair=2 then 1 else 0),by
    have bound : base right≤2 := by unfold base; have h:=right.isLt;omega
    by_cases e : pair=2 <;> simp [e] <;> omega⟩
private def rightAttach (right : Fin 3) (pair : Fin 3) : Fin 6 :=
  ⟨base right+(if pair=0 then 2 else 3),by
    have bound : base right≤2 := by unfold base; have h:=right.isLt;omega
    by_cases e : pair=0 <;> simp [e] <;> omega⟩

def allowed (full less missed i j k : Fin 6) : Option (Fin 6)→Option (Fin 6)→Prop
  | none,none => False
  | some x,none | none,some x => x=i ∨ x=j ∨ x=k
  | some x,some y =>
      x.val+1=y.val ∨ y.val+1=x.val ∨ (x=full ∧ y≠full) ∨ (y=full ∧ x≠full) ∨
        (x=less ∧ y≠less ∧ y≠missed) ∨ (y=less ∧ x≠less ∧ x≠missed)

private instance (f l m i j k : Fin 6) (x y : Option (Fin 6)) :
    Decidable (allowed f l m i j k x y) := by
  cases x <;> cases y <;> unfold allowed <;> infer_instance

def Third (i j k : Fin 6) : Prop :=
  k≠i ∧ k.val+1≠i.val ∧ i.val+1≠k.val ∧
  k≠j ∧ k.val+1≠j.val ∧ j.val+1≠k.val

private instance (i j k : Fin 6) : Decidable (Third i j k) := by unfold Third;infer_instance

private def code (right : Fin 3) (rotated : Bool) (pair : Fin 3) (missed k : Fin 6) : Nat :=
  (((right.val*2+(if rotated then 1 else 0))*3+pair.val)*6+missed.val)*6+k.val

private def orders : Nat→List (Option (Fin 6))
  | 4 => [some 0, some 1, some 3, some 2, none, some 4, some 5]
  | 5 => [some 0, some 1, some 3, some 4, some 2, none, some 5]
  | 10 => [some 0, some 1, some 3, some 2, none, some 4, some 5]
  | 11 => [some 0, some 1, some 3, some 4, some 2, none, some 5]
  | 16 => [some 0, some 1, some 3, some 2, none, some 4, some 5]
  | 17 => [some 0, some 1, some 3, some 4, some 2, none, some 5]
  | 22 => [some 0, some 1, some 3, some 2, none, some 4, some 5]
  | 23 => [some 0, some 1, some 3, some 4, some 2, none, some 5]
  | 28 => [some 0, some 1, some 3, some 2, none, some 4, some 5]
  | 29 => [some 0, some 1, some 4, some 3, some 2, none, some 5]
  | 34 => [some 0, some 1, some 3, some 2, none, some 4, some 5]
  | 35 => [some 0, some 1, some 3, some 4, some 2, none, some 5]
  | 41 => [some 0, some 1, some 2, some 4, some 3, none, some 5]
  | 47 => [some 0, some 1, some 2, some 4, some 3, none, some 5]
  | 53 => [some 0, some 1, some 2, some 4, some 3, none, some 5]
  | 59 => [some 0, some 1, some 2, some 4, some 3, none, some 5]
  | 65 => [some 0, some 2, some 1, some 4, some 3, none, some 5]
  | 71 => [some 0, some 1, some 2, some 4, some 3, none, some 5]
  | 77 => [some 0, some 1, some 2, some 4, some 3, none, some 5]
  | 83 => [some 0, some 1, some 2, some 4, some 3, none, some 5]
  | 89 => [some 0, some 1, some 2, some 4, some 3, none, some 5]
  | 95 => [some 0, some 1, some 2, some 4, some 3, none, some 5]
  | 101 => [some 0, some 2, some 1, some 4, some 3, none, some 5]
  | 107 => [some 0, some 1, some 2, some 4, some 3, none, some 5]
  | 112 => [some 0, some 1, some 3, some 2, none, some 4, some 5]
  | 113 => [some 0, some 1, some 3, some 4, some 2, none, some 5]
  | 118 => [some 0, some 1, some 3, some 2, none, some 4, some 5]
  | 119 => [some 0, some 1, some 3, some 4, some 2, none, some 5]
  | 124 => [some 0, some 1, some 3, some 2, none, some 4, some 5]
  | 125 => [some 0, some 1, some 3, some 4, some 2, none, some 5]
  | 130 => [some 0, none, some 2, some 3, some 4, some 1, some 5]
  | 131 => [some 0, some 1, some 4, some 3, some 2, none, some 5]
  | 136 => [some 0, some 1, some 3, some 2, none, some 4, some 5]
  | 137 => [some 0, some 1, some 3, some 4, some 2, none, some 5]
  | 142 => [some 0, some 1, some 3, some 2, none, some 4, some 5]
  | 143 => [some 0, some 1, some 3, some 4, some 2, none, some 5]
  | 149 => [some 0, some 1, some 2, some 4, some 3, none, some 5]
  | 155 => [some 0, some 1, some 2, some 4, some 3, none, some 5]
  | 161 => [some 0, some 1, some 2, some 4, some 3, none, some 5]
  | 167 => [some 0, some 1, some 2, some 4, some 3, none, some 5]
  | 173 => [some 0, some 1, some 2, some 4, some 3, none, some 5]
  | 179 => [some 0, some 1, some 2, some 4, some 3, none, some 5]
  | 185 => [some 0, some 1, some 2, some 4, some 3, none, some 5]
  | 191 => [some 0, some 1, some 2, some 4, some 3, none, some 5]
  | 197 => [some 0, some 1, some 2, some 4, some 3, none, some 5]
  | 203 => [some 0, some 1, some 2, some 4, some 3, none, some 5]
  | 209 => [some 0, some 1, some 2, some 4, some 3, none, some 5]
  | 215 => [some 0, some 1, some 2, some 4, some 3, none, some 5]
  | 221 => [some 0, some 1, some 2, some 4, some 3, none, some 5]
  | 227 => [some 0, some 1, some 2, some 4, some 3, none, some 5]
  | 233 => [some 0, some 1, some 2, some 4, some 3, none, some 5]
  | 239 => [some 0, some 1, some 2, some 4, some 3, none, some 5]
  | 245 => [some 0, some 1, some 2, some 4, some 3, none, some 5]
  | 251 => [some 0, some 1, some 2, some 4, some 3, none, some 5]
  | 288 => [some 0, some 1, some 2, none, some 4, some 3, some 5]
  | 294 => [some 0, some 1, some 2, none, some 4, some 3, some 5]
  | 300 => [some 0, some 1, some 2, none, some 4, some 3, some 5]
  | 306 => [some 0, some 1, some 2, none, some 4, some 3, some 5]
  | 312 => [some 0, some 1, some 2, none, some 4, some 3, some 5]
  | 318 => [some 0, some 1, some 3, some 2, none, some 4, some 5]
  | 329 => [some 0, some 1, some 2, some 4, some 3, none, some 5]
  | 335 => [some 0, some 1, some 2, some 4, some 3, none, some 5]
  | 341 => [some 0, some 1, some 2, some 4, some 3, none, some 5]
  | 347 => [some 0, some 1, some 2, some 4, some 3, none, some 5]
  | 353 => [some 0, some 2, some 1, none, some 3, some 4, some 5]
  | 359 => [some 0, some 1, some 2, some 4, some 3, none, some 5]
  | 396 => [some 0, some 1, some 2, none, some 4, some 3, some 5]
  | 402 => [some 0, some 1, some 2, none, some 4, some 3, some 5]
  | 408 => [some 0, some 1, some 2, none, some 4, some 3, some 5]
  | 414 => [some 0, some 1, some 2, none, some 4, some 3, some 5]
  | 420 => [some 0, some 1, some 2, none, some 4, some 3, some 5]
  | 426 => [some 0, some 1, some 2, none, some 4, some 3, some 5]
  | 432 => [some 0, some 1, some 2, none, some 4, some 3, some 5]
  | 438 => [some 0, some 1, some 2, none, some 4, some 3, some 5]
  | 444 => [some 0, some 1, some 2, none, some 4, some 3, some 5]
  | 450 => [some 0, some 1, some 2, none, some 4, some 3, some 5]
  | 456 => [some 0, some 1, some 2, none, some 4, some 3, some 5]
  | 462 => [some 0, some 1, some 2, none, some 4, some 3, some 5]
  | 468 => [some 0, some 1, some 3, some 4, some 2, none, some 5]
  | 474 => [some 0, some 1, some 3, some 4, some 2, none, some 5]
  | 480 => [some 0, some 1, some 4, some 3, some 2, none, some 5]
  | 486 => [some 0, some 1, some 3, some 4, some 2, none, some 5]
  | 492 => [some 0, some 1, some 3, some 4, some 2, none, some 5]
  | 498 => [some 0, some 1, some 3, some 4, some 2, none, some 5]
  | 504 => [some 0, some 1, some 2, some 4, some 3, none, some 5]
  | 505 => [some 0, some 1, some 2, some 4, some 3, none, some 5]
  | 510 => [some 0, some 1, some 2, some 4, some 3, none, some 5]
  | 511 => [some 0, some 1, some 2, some 4, some 3, none, some 5]
  | 516 => [some 0, some 4, some 1, some 2, some 3, none, some 5]
  | 517 => [some 0, some 4, some 1, some 2, some 3, none, some 5]
  | 522 => [some 0, some 1, some 2, some 4, some 3, none, some 5]
  | 523 => [some 0, some 1, some 2, some 4, some 3, none, some 5]
  | 528 => [some 0, some 1, some 2, some 4, some 3, none, some 5]
  | 529 => [some 0, some 1, some 2, some 4, some 3, none, some 5]
  | 534 => [some 0, some 1, some 2, some 4, some 3, none, some 5]
  | 535 => [some 0, some 1, some 2, some 4, some 3, none, some 5]
  | 540 => [some 0, some 1, some 2, none, some 4, some 3, some 5]
  | 546 => [some 0, some 1, some 2, none, some 4, some 3, some 5]
  | 552 => [some 0, some 1, some 2, none, some 4, some 3, some 5]
  | 558 => [some 0, some 1, some 2, none, some 4, some 3, some 5]
  | 564 => [some 0, some 1, some 2, none, some 4, some 3, some 5]
  | 570 => [some 0, some 1, some 3, some 2, none, some 4, some 5]
  | 576 => [some 0, some 1, some 3, some 4, some 2, none, some 5]
  | 582 => [some 0, some 1, some 4, some 3, some 2, none, some 5]
  | 588 => [some 0, some 1, some 3, some 4, some 2, none, some 5]
  | 594 => [some 0, some 1, some 3, some 4, some 2, none, some 5]
  | 600 => [some 0, some 1, some 3, some 4, some 2, none, some 5]
  | 606 => [some 0, some 1, some 3, some 4, some 2, none, some 5]
  | 612 => [some 0, some 1, some 2, some 4, some 3, none, some 5]
  | 613 => [some 0, some 1, some 2, some 4, some 3, none, some 5]
  | 618 => [some 0, some 1, some 2, some 4, some 3, none, some 5]
  | 619 => [some 0, some 1, some 2, some 4, some 3, none, some 5]
  | 624 => [some 0, some 1, some 2, some 4, some 3, none, some 5]
  | 625 => [some 0, some 1, some 2, some 4, some 3, none, some 5]
  | 630 => [some 0, some 1, some 2, some 4, some 3, none, some 5]
  | 631 => [some 0, some 1, some 2, some 4, some 3, none, some 5]
  | 636 => [some 0, some 1, some 2, some 4, some 3, none, some 5]
  | 637 => [some 0, some 1, some 2, some 4, some 3, none, some 5]
  | 642 => [some 0, some 1, some 2, some 4, some 3, none, some 5]
  | 643 => [some 0, some 1, some 2, some 4, some 3, none, some 5]
  | _ => []

private def atIndex (xs : List (Option (Fin 6))) (i : Nat) : Option (Fin 6) := xs[i]?.getD none

private def fits (full less missed i j k : Fin 6) (xs : List (Option (Fin 6))) : Prop :=
  xs.length=7 ∧ xs.Nodup ∧ atIndex xs 0=some 0 ∧ atIndex xs 6=some 5 ∧
    ∀ r : Fin 6,allowed full less missed i j k (atIndex xs r.val) (atIndex xs (r.val+1))

private instance (f l m i j k : Fin 6) (xs : List (Option (Fin 6))) :
    Decidable (fits f l m i j k xs) := by unfold fits;infer_instance

private theorem checked : ∀ (right : Fin 3) (rotated : Bool) (pair : Fin 3) (missed k : Fin 6),
    Third (leftAttach right pair) (rightAttach right pair) k →
      fits (firstCenter right rotated) (secondCenter right rotated) missed (leftAttach right pair)
        (rightAttach right pair) k (orders (code right rotated pair missed k)) := by decide +kernel

theorem choose {h : Nat} (room : h≤2) {full less missed i j k : Fin 6}
    (centers : (full.val=h+1 ∧ less.val=h+2) ∨ (full.val=h+2 ∧ less.val=h+1))
    (pairRange : h ≤ i.val ∧ i.val+1<j.val ∧ j.val≤h+3) (third : Third i j k) :
    ∃ f : Fin 7→Option (Fin 6), Function.Injective f ∧ f 0=some 0 ∧ f 6=some 5 ∧
      ∀ r : Fin 6,allowed full less missed i j k (f r.castSucc) (f r.succ) := by
  let right : Fin 3 := ⟨h,by omega⟩
  have hEq : base right=h := rfl
  let rotated := decide (full.val=h+2)
  have fullEq : firstCenter right rotated=full := by
    apply Fin.ext
    change base right+(if rotated then 2 else 1)=full.val
    rw [hEq]
    rcases centers with ⟨a,b⟩|⟨a,b⟩
    · have no : full.val≠h+2 := by omega
      simp [rotated,no,a]
    simp [rotated,a]
  have lessEq : secondCenter right rotated=less := by
    apply Fin.ext
    change base right+(if rotated then 1 else 2)=less.val
    rw [hEq]
    rcases centers with ⟨a,b⟩|⟨a,b⟩
    · have no : full.val≠h+2 := by omega
      simp [rotated,no,b]
    simp [rotated,a,b]
  let pair : Fin 3 := if i.val=h then if j.val=h+2 then 0 else 1 else 2
  have iEq : leftAttach right pair=i := by
    apply Fin.ext
    change base right+(if pair=2 then 1 else 0)=i.val
    rw [hEq]
    by_cases same : i.val=h
    · by_cases last : j.val=h+2 <;> simp [pair,same,last]
    have next : i.val=h+1 := by omega
    simp [pair,same,next]
  have jEq : rightAttach right pair=j := by
    apply Fin.ext
    change base right+(if pair=0 then 2 else 3)=j.val
    rw [hEq]
    by_cases same : i.val=h
    · by_cases last : j.val=h+2
      · simp [pair,same,last]
      have next : j.val=h+3 := by omega
      simp [pair,same,last,next]
    have next : j.val=h+3 := by omega
    simp [pair,same,next]
  let route := orders (code right rotated pair missed k)
  obtain ⟨sz,nod,start,finish,steps⟩ :
      fits full less missed i j k route := by
    have proof := checked right rotated pair missed k (by simpa only [iEq,jEq] using third)
    simpa only [fullEq,lessEq,iEq,jEq] using proof
  let f (t : Fin 7) := atIndex route t.val
  have injective : Function.Injective f := by
    intro a b same
    have aFits : a.val<route.length := by have stock:=a.isLt;omega
    have bFits : b.val<route.length := by have stock:=b.isLt;omega
    apply Fin.ext
    apply nod.eq_of_getElem_eq aFits bFits
    simpa only [f,atIndex,getElem?_pos route a.val aFits,
      getElem?_pos route b.val bFits,Option.getD_some] using same
  exact ⟨f,injective,start,finish,steps⟩

#print axioms choose
end Erdos556External.Odd36FiveThreeOrder
