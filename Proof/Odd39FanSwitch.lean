module
import all Odd39SingleFanOrders
import all Odd39DoubleFanOrders
import all Odd39FanPathLift

namespace Erdos556External.Odd39FanSwitch

open SimpleGraph Erdos556.OddWindows TwoPathExtension Odd39FanPathLift
open ThreeSegmentFan (Exterior)
set_option autoImplicit false
universe u

def centers {V : Type u} {G : SimpleGraph V} (Q : Path G.Adj 7) (h : Nat) : Prop :=
  ∀ i j : Fin 7,i≠j → (i.val=h+1 ∨ i.val=h+2) → G.Adj (Q.vertex i) (Q.vertex j)

theorem single {V : Type u} {p : Nat} (G : SimpleGraph V) (P : Path G.Adj (p+1))
    (Q : Path G.Adj 7) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (h : Nat) (whereAt : h=0 ∨ h=3) (full : centers Q h)
    (a b : Fin 4) (gap : a.val+2≤b.val) (w : Exterior P Q apart)
    (left : ∀ i : Fin 7,i.val=h+a.val → G.Adj (Q.vertex i) w.val.val)
    (right : ∀ i : Fin 7,i.val=h+b.val → G.Adj (Q.vertex i) w.val.val) :
    OutsideExtension P Q := by
  let ext : Fin 1→Exterior P Q apart := fun _=>w
  have singleton : Function.Injective ext := fun _ _ _=>Subsingleton.elim _ _
  have outside : label ext 7=w.val.val := extra_label ext 0
  obtain ⟨f,inj,head,tail,chain⟩ := Odd39SingleFanOrders.choose h whereAt a b gap
  apply lift ext singleton f inj (by decide : 1≤1) (by decide) head tail
  intro k
  let i := f k.castSucc
  let j := f k.succ
  change G.Adj (label ext i) (label ext j)
  have links : Odd39SingleFanOrders.links h a b i j := chain k
  rcases links with ⟨low,next⟩|⟨low,next⟩|⟨boundI,boundJ,ne,all⟩|⟨out,hit⟩|⟨out,hit⟩
  · exact consecutive ext low next
  · exact (consecutive ext low next).symm
  · rw [core_label ext i (by omega),core_label ext j (by omega)]
    have ne' : (⟨i.val,by omega⟩ : Fin 7)≠⟨j.val,by omega⟩ := fun eq=>ne (Fin.ext (congrArg (fun t : Fin 7=>t.val) eq))
    rcases all with iOne|iTwo|jOne|jTwo
    · exact full _ _ ne' (Or.inl iOne)
    · exact full _ _ ne' (Or.inr iTwo)
    · exact (full _ _ ne'.symm (Or.inl jOne)).symm
    exact (full _ _ ne'.symm (Or.inr jTwo)).symm
  · have jSmall : j.val<7 := by have := b.isLt;have := a.isLt;rcases whereAt with rfl|rfl <;> omega
    rw [out,outside,core_label ext j jSmall]
    exact (hit.elim (left ⟨j.val,jSmall⟩) (right ⟨j.val,jSmall⟩)).symm
  have iSmall : i.val<7 := by have := b.isLt;have := a.isLt;rcases whereAt with rfl|rfl <;> omega
  rw [out,outside,core_label ext i iSmall]
  exact hit.elim (left ⟨i.val,iSmall⟩) (right ⟨i.val,iSmall⟩)

def row {V : Type u} {G : SimpleGraph V} (Q : Path G.Adj 7) (b c : V) (i : Fin 4) : V :=
  if i=0 then Q.vertex 1 else if i=1 then Q.vertex 3 else if i=2 then b else c

theorem double {V : Type u} {p : Nat} (G : SimpleGraph V) (P : Path G.Adj (p+1))
    (Q : Path G.Adj 7) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (b c w : Exterior P Q apart) (bc : b≠c) (bw : b≠w) (cw : c≠w)
    (evenB : ∀ i : Fin 7,i.val%2=0 → G.Adj (Q.vertex i) b.val.val)
    (evenC : ∀ i : Fin 7,i.val%2=0 → G.Adj (Q.vertex i) c.val.val)
    (a d : Fin 4) (ordered : a<d)
    (left : G.Adj (row Q b.val.val c.val.val a) w.val.val)
    (right : G.Adj (row Q b.val.val c.val.val d) w.val.val) :
    OutsideExtension P Q := by
  let ext (i : Fin 3) : Exterior P Q apart := if i=0 then b else if i=1 then c else w
  have extCases (i : Fin 3) : i=0 ∨ i=1 ∨ i=2 := by omega
  have once : Function.Injective ext := by
    intro x y eq
    rcases extCases x with rfl|rfl|rfl <;> rcases extCases y with rfl|rfl|rfl <;>
      simp_all [ext,bc,bc.symm,bw,bw.symm,cw,cw.symm]
  have outB : label ext 7=b.val.val := extra_label ext 0
  have outC : label ext 8=c.val.val := extra_label ext 1
  have outW : label ext 9=w.val.val := extra_label ext 2
  have lab (i : Fin 4) : label ext (Odd39DoubleFanOrders.target i)=row Q b.val.val c.val.val i := by
    have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
    rcases cases with rfl|rfl|rfl|rfl
    · exact core_label ext 1 (by decide)
    · exact core_label ext 3 (by decide)
    · exact outB
    exact outC
  obtain ⟨f,inj,head,tail,chain⟩ := Odd39DoubleFanOrders.choose a d ordered
  apply lift ext once f inj (by decide : 1≤2) (by decide) head tail
  intro k
  let i := f k.castSucc
  let j := f k.succ
  change G.Adj (label ext i) (label ext j)
  have links : Odd39DoubleFanOrders.links a d i j := chain k
  have evenHit {x y : Fin 10} (low : x.val≤6) (even : x.val%2=0) (outside : y=7 ∨ y=8) :
      G.Adj (label ext x) (label ext y) := by
    rw [core_label ext x (by omega)]
    rcases outside with h|h
    · rw [h,outB]
      exact evenB _ even
    rw [h,outC]
    exact evenC _ even
  rcases links with ⟨low,next⟩|⟨low,next⟩|⟨low,even,out⟩|⟨low,even,out⟩|⟨wi,hit⟩|⟨wj,hit⟩
  · exact consecutive ext low next
  · exact (consecutive ext low next).symm
  · exact evenHit low even out
  · exact (evenHit low even out).symm
  · rw [wi,outW]
    rcases hit with h|h
    · rw [h,lab]
      exact left.symm
    rw [h,lab]
    exact right.symm
  rw [wj,outW]
  rcases hit with h|h
  · rwa [h,lab]
  rwa [h,lab]

#print axioms single
#print axioms double
end Erdos556External.Odd39FanSwitch
