module
import all C32Q3FanPayment

namespace Erdos556External.C45Q3FanSchedule

open SimpleGraph Erdos556.OddWindows PathExtension Odd29ContactRoutes
open Odd34FanData Odd31ThreeFanData C36ThreeFanData C32Q3FanPayment
open PathDoubleSweep (contacts)
open scoped BigOperators
set_option autoImplicit false
universe u

def PlanFor (E : Edges) (W : Cover 3) (four : W.rows.length=4) : Prop :=
  ∀ {V : Type u} {p m : Nat} (G : SimpleGraph V) (P : Path G.Adj (p+1))
    (label : Fin 6→V) (once : Function.Injective label) (away : ∀ i a,P.vertex i≠label a)
    (absent : ¬Extends P) (physical : ∀ a b,link E a b→G.Adj (label a) (label b))
    (long : 16≤p) (roof : p≤42) (one : 5≤m),
    (m≤2 → ∃ i j : Fin (p+1), i.val+8=j.val ∧
      G.Adj (label 0) (P.vertex i) ∧ G.Adj (label 3) (P.vertex j)) →
    (∑ r : Fin W.rows.length,contacts P (label (W.atRow r)))+charged E W≤p+6+m

def cells (normal : Fin 14→List Cell) (p : Fin 43) : List Cell :=
  if short : p.val≤29 then normal ⟨p.val-16,by omega⟩ else
    normal 0++normal ⟨p.val-33,by have h:=p.isLt;omega⟩

def Verified (E : Edges) (S : Roads 6) (paid : Nat) (normal : Fin 14→List Cell) : Prop :=
  ∀ p : Fin 43,16≤p.val →
    tilesChecked E S (p.val+1) 0 (p.val+11-paid) true (cells normal p)

instance (E : Edges) (S : Roads 6) (paid : Nat) (normal : Fin 14→List Cell) :
    Decidable (Verified E S paid normal) := by
  unfold Verified
  infer_instance

theorem pay {E : Edges} {W : Cover 3} (four : W.rows.length=4)
    (S : Roads 6) (rowEq : ∀ i : Fin 4,S.rows i=W.atRow (Fin.cast four.symm i))
    (minimal : ∀ a b,adjacency S.edges a b→link E a b) (bounded : charged E W≤16)
    (normal : Fin 14→List Cell) (valid : Verified E S (charged E W) normal) :
    PlanFor E W four := by
  intro V p m G P label once away absent physical long roof one _
  let index : Fin 43 := ⟨p,by omega⟩
  have rename := Equiv.sum_comp (finCongr four.symm) (fun r : Fin W.rows.length=>contacts P (label (W.atRow r)))
  simp only [finCongr_apply,←rowEq] at rename
  rw [←rename]
  have bill := valid index long
  have payment := use_table G P label once away absent E physical S minimal true (cells normal index) bill
    (fun impossible=>Bool.noConfusion impossible)
  change _≤p+11-charged E W at payment
  omega

#print axioms pay
end Erdos556External.C45Q3FanSchedule
