module
import all Odd36SixDetourMixedOrders
import all Erdos556External.Even47DetourIncidence

namespace Erdos556External.Odd36SixDetourMixedRoutes

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open ThreeSegmentFan (Exterior)
open Odd37MixedOrders (rowIndex)
open Odd36SixDetourMixedOrders
open scoped Classical BigOperators

set_option autoImplicit false
universe u

def rows {V : Type u} {edge : V→V→Prop} (T : Path edge 7) (b c : V) (i : Fin 4) : V :=
  if i=0 then T.vertex 1 else if i=1 then T.vertex 3 else if i=2 then b else c

def coreLabel {V : Type u} {edge : V→V→Prop} (Q : Path edge 7) (c : V) (i : Fin 10) : V :=
  if small : i.val<7 then Q.vertex ⟨i.val,small⟩ else c

theorem extend {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 7) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (b c z : Exterior P Q apart) (bc : b.val≠c.val) (bz : b.val≠z.val) (cz : c.val≠z.val)
    (evenB : ∀ j : Fin 7,j.val%2=0→G.Adj (Q.vertex j) b.val.val)
    (c0 : G.Adj (Q.vertex 0) c.val.val) (c2 : G.Adj (Q.vertex 2) c.val.val)
    (M : Finset (Fin 9)) (physical : ∀ i∈M,G.Adj
      (coreLabel Q c.val.val (code i).1) (coreLabel Q c.val.val (code i).2))
    (hit : List (Fin 4))
    (recruit : ∀ r∈hit,G.Adj (rows (liftOutside P Q apart) b.val c.val r).val z.val.val)
    (xs : List (Fin 10)) (ready : Fits M hit xs) : OutsideExtension P Q := by
  let T := liftOutside P Q apart
  let ext (i : Fin 3) : Outside P := if i=0 then b.val else if i=1 then c.val else z.val
  let label (i : Fin 10) : Outside P := Fin.addCases (m:=7) (n:=3) T.vertex ext i
  have extInj : Function.Injective ext := by
    intro i j eq
    have iAlt : i=0 ∨ i=1 ∨ i=2 := by omega
    have jAlt : j=0 ∨ j=1 ∨ j=2 := by omega
    rcases iAlt with rfl|rfl|rfl <;> rcases jAlt with rfl|rfl|rfl <;>
      simp_all [ext,Ne.symm bc,Ne.symm bz,Ne.symm cz]
  have outside (i : Fin 7) (j : Fin 3) : T.vertex i≠ext j := by
    have options : j=0 ∨ j=1 ∨ j=2 := by omega
    rcases options with rfl|rfl|rfl
    · exact b.property i
    · exact c.property i
    exact z.property i
  have once : Function.Injective label := by
    intro i j
    refine Fin.addCases (m:=7) (n:=3) ?_ ?_ i <;> refine Fin.addCases (m:=7) (n:=3) ?_ ?_ j
    · intro b a eq
      have body : T.vertex a=T.vertex b := by simpa [label,Fin.addCases_left] using eq
      exact congrArg (Fin.castAdd 3) (T.injective body)
    · intro b a eq
      have body : T.vertex a=ext b := by simpa [label,Fin.addCases_left,Fin.addCases_right] using eq
      exact False.elim (outside a b body)
    · intro b a eq
      have body : T.vertex b=ext a := by simpa [label,Fin.addCases_left,Fin.addCases_right] using eq.symm
      exact False.elim (outside b a body)
    intro b a eq
    have body : ext a=ext b := by simpa [label,Fin.addCases_right] using eq
    exact congrArg (Fin.natAdd 7) (extInj body)
  have old (i : Fin 10) (small : i.val<7) : (label i).val=Q.vertex ⟨i.val,small⟩ := by
    let k : Fin 7 := ⟨i.val,small⟩
    have eq : i=k.castAdd 3 := Fin.ext rfl
    calc
      (label i).val = (label (k.castAdd 3)).val := congrArg (fun j=>(label j).val) eq
      _ = Q.vertex k := by
        change ((Fin.addCases T.vertex ext (k.castAdd 3)) : Outside P).val=Q.vertex k
        rw [Fin.addCases_left]
        rfl
  have x7 : label 7=b.val := rfl
  have x8 : label 8=c.val := rfl
  have x9 : label 9=z.val := rfl
  have actualRow (j : Fin 4) : label (rowIndex j)=rows T b.val c.val j := by
    have options : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
    rcases options with rfl|rfl|rfl|rfl <;> rfl
  have known (i : Fin 9) : (label (code i).1).val=coreLabel Q c.val.val (code i).1 ∧
      (label (code i).2).val=coreLabel Q c.val.val (code i).2 := by
    have alt : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 := by omega
    rcases alt with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨rfl,rfl⟩
  have realize (x y : Fin 10) (link : oneWay M hit x y) : G.Adj (label x).val (label y).val := by
    unfold oneWay at link
    rcases link with ⟨step,small⟩|⟨rfl,small,even⟩|⟨rfl,rfl|rfl⟩|⟨i,has,e⟩|⟨rfl,r,mem,rfl⟩
    · rw [old x (by omega),old y small]
      let j : Fin 6 := ⟨x.val,by omega⟩
      have first : j.castSucc=(⟨x.val,by omega⟩ : Fin 7) := Fin.ext rfl
      have last : j.succ=(⟨y.val,small⟩ : Fin 7) := Fin.ext step
      have edge := Q.step j
      change G.Adj (Q.vertex j.castSucc) (Q.vertex j.succ) at edge
      rwa [first,last] at edge
    · rw [x7,old y small]
      exact (evenB _ even).symm
    · exact c0.symm
    · exact c2.symm
    · rw [←show (code i).1=x from congrArg Prod.fst e,
        ←show (code i).2=y from congrArg Prod.snd e,(known i).1,(known i).2]
      exact physical i has
    rw [x9,actualRow]
    exact (recruit r mem).symm
  obtain ⟨sizes,nod,start,finish,steps⟩ := ready
  have build (d : Nat) (lo : 1≤d) (hi : d≤2) (size : xs.length=6+d+1) : OutsideExtension P Q := by
    let order (i : Fin (6+d+1)) := atIndex xs i.val
    have inj : Function.Injective order := by
      intro a b same
      have aFits : a.val<xs.length := by omega
      have bFits : b.val<xs.length := by omega
      apply Fin.ext
      apply nod.eq_of_getElem_eq aFits bFits
      simpa only [order,atIndex,getElem?_pos xs a.val aFits,getElem?_pos xs b.val bFits,
        Option.getD_some] using same
    let R : Path G.Adj (6+d+1) :=
      { vertex := fun j=>(label (order j)).val
        injective := fun _ _ eq=>inj (once (Subtype.ext eq))
        step := by
          intro j
          have edge := steps ⟨j.val,by have := j.isLt; omega⟩
          rcases edge with left|right
          · exact realize _ _ left
          exact (realize _ _ right).symm }
    refine ⟨d,lo,hi,R,?_,?_,fun i j=>(label (order j)).property i⟩
    · change (label (atIndex xs 0)).val=Q.vertex 0
      rw [start]
      rfl
    have last : xs.length-1=6+d := by omega
    change (label (atIndex xs (6+d))).val=Q.vertex 6
    rw [←last,finish]
    rfl
  rcases sizes with size|size
  · exact build 1 (by decide) (by decide) size
  exact build 2 (by decide) (by decide) size

#print axioms extend
end Erdos556External.Odd36SixDetourMixedRoutes
