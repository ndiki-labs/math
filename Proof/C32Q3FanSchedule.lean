module
import all C32Q3FanPayment

namespace Erdos556External.C32Q3FanSchedule

open SimpleGraph Erdos556.OddWindows PathExtension Odd29ContactRoutes
open Odd34FanData Odd31ThreeFanData C36ThreeFanData C32Q3FanPayment
open PathDoubleSweep (contacts)
open scoped BigOperators
set_option autoImplicit false
universe u

def total (cells : List Cell) : Nat :=
  (cells.map Cell.quota).sum

def StandardOK (E : Edges) (S : Roads 6) (paid : Nat) (normal : Fin 14→List Cell) : Prop :=
  ∀ n, total (normal n)+paid≤n.val+25 ∧ tilesChecked E S (n.val+17) 0 (total (normal n)) true (normal n)

instance (E : Edges) (S : Roads 6) (paid : Nat) (normal : Fin 14→List Cell) :
    Decidable (StandardOK E S paid normal) := by
  unfold StandardOK
  infer_instance

def AnchoredOK (E : Edges) (S : Roads 6) (paid : Nat)
    (normal : Fin 14→List Cell) (fixed : Fin 14→Fin 22→List Cell) : Prop :=
  ∀ n (i : Fin 22),i.val+8≤n.val+16 → n.val+23<total (normal n)+paid →
    tilesChecked E S (n.val+17) i.val (n.val+23-paid) false (fixed n i)

instance (E : Edges) (S : Roads 6) (paid : Nat) (normal : Fin 14→List Cell)
    (fixed : Fin 14→Fin 22→List Cell) : Decidable (AnchoredOK E S paid normal fixed) := by
  unfold AnchoredOK
  infer_instance

def PlanFor (E : Edges) (W : Cover 3) (four : W.rows.length=4) : Prop :=
  ∀ {V : Type u} {p m : Nat} (G : SimpleGraph V) (P : Path G.Adj (p+1))
    (label : Fin 6→V) (once : Function.Injective label) (away : ∀ i a,P.vertex i≠label a)
    (absent : ¬Extends P) (physical : ∀ a b,link E a b→G.Adj (label a) (label b))
    (long : 16≤p) (roof : p≤29) (one : 1≤m),
    (m≤2 → ∃ i j : Fin (p+1), i.val+8=j.val ∧
      G.Adj (label 0) (P.vertex i) ∧ G.Adj (label 3) (P.vertex j)) →
    (∑ r : Fin W.rows.length,contacts P (label (W.atRow r)))+charged E W≤p+6+m

theorem pay {E : Edges} {W : Cover 3} (four : W.rows.length=4)
    (S : Roads 6) (rowEq : ∀ i : Fin 4,S.rows i=W.atRow (Fin.cast four.symm i))
    (minimal : ∀ a b,adjacency S.edges a b→link E a b)
    (costLimit : charged E W≤16)
    (normal : Fin 14→List Cell) (fixed : Fin 14→Fin 22→List Cell)
    (ordinary : StandardOK E S (charged E W) normal)
    (anchored : AnchoredOK E S (charged E W) normal fixed) :
    PlanFor E W four := by
  intro V p m G P label once away absent physical long roof one required
  let n : Fin 14 := ⟨p-16,by omega⟩
  have size : n.val+16=p := by dsimp [n];omega
  have old := (ordinary n).1
  have columnCount : n.val+17=p+1 := by omega
  have rename := Equiv.sum_comp (finCongr four.symm) (fun r : Fin W.rows.length=>contacts P (label (W.atRow r)))
  simp only [finCongr_apply,←rowEq] at rename
  rw [←rename]
  by_cases salary : total (normal n)+charged E W≤p+6+m
  · have bill : tilesChecked E S (p+1) 0 (total (normal n)) true (normal n) :=
      columnCount ▸ (ordinary n).2
    have pay := use_table G P label once away absent E physical S minimal true (normal n) bill (fun impossible=>Bool.noConfusion impossible)
    omega
  have tight : m≤2 := by omega
  obtain ⟨i,j,gap,first,last⟩ := required tight
  let head : Fin 22 := ⟨i.val,by have hi:=j.isLt; omega⟩
  have bill := anchored n head (by dsimp [head];omega) (by omega)
  rw [columnCount] at bill
  have pay := use_table G P label once away absent E physical S minimal false (fixed n head) bill
    (fun _=>⟨i,j,rfl,gap.symm,first,last⟩)
  have nonneg : charged E W≤n.val+23 := by omega
  omega

end Erdos556External.C32Q3FanSchedule
