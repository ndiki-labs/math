module
import all Odd37ThreeContactsOrder

namespace Erdos556External.Odd37SixDetourThreeContacts
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open ThreeSegmentFan (Exterior)
open Odd37ThreeContactsOrder (Third allowed)
set_option autoImplicit false
universe u

private theorem outside_detour_from_order {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (6+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (w : Exterior P Q apart) (tag : Fin 8→Option (Fin 7)) (injective : Function.Injective tag)
    (first : tag 0=some 0) (last : tag 7=some 6)
    (chain : ∀ i : Fin 7,G.Adj ((tag i.castSucc).elim w.val.val Q.vertex)
      ((tag i.succ).elim w.val.val Q.vertex)) : OutsideExtension P Q := by
  let label (r : Option (Fin 7)) := r.elim w.val.val Q.vertex
  have distinct : Function.Injective label := by
    intro a b same
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some j => exact (w.property j (Subtype.ext same.symm)).elim
    | some i =>
      cases b with
      | none => exact (w.property i (Subtype.ext same)).elim
      | some j => exact congrArg some (Q.injective same)
  let R : Path G.Adj (6+1+1) := ⟨label∘tag,distinct.comp injective,chain⟩
  refine ⟨1,by decide,by decide,R,congrArg label first,congrArg label last,?_⟩
  intro i j
  change P.vertex i≠label (tag j)
  cases tag j with
  | none => exact w.val.property i
  | some a => exact apart i a

theorem extend {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 7) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (h : Nat) (side : h=0 ∨ h=3) (full less missed : Fin 7)
    (centers : (full.val=h+1 ∧ less.val=h+2) ∨ (full.val=h+2 ∧ less.val=h+1))
    (fullStar : ∀ t,t≠full → G.Adj (Q.vertex full) (Q.vertex t))
    (lessStar : ∀ t,t≠less → t≠missed → G.Adj (Q.vertex less) (Q.vertex t))
    (w : Exterior P Q apart) (i j k : Fin 7)
    (pair : h ≤ i.val ∧ i.val+1<j.val ∧ j.val≤h+3)
    (third : Third i j k)
    (first : G.Adj (Q.vertex i) w.val.val) (second : G.Adj (Q.vertex j) w.val.val)
    (other : G.Adj (Q.vertex k) w.val.val) : OutsideExtension P Q := by
  obtain ⟨f,once,start,finish,steps⟩ := Odd37ThreeContactsOrder.choose side centers pair third
  apply outside_detour_from_order G P Q apart w f once start finish
  have actual (a b : Fin 7) (successor : a.val+1=b.val) : G.Adj (Q.vertex a) (Q.vertex b) := by
    let index : Fin 6 := ⟨a.val,by have h:=b.isLt;omega⟩
    have left : (⟨index.val,by have h:=index.isLt;omega⟩ : Fin 7)=a := Fin.ext rfl
    have right : (⟨index.val+1,by have h:=index.isLt;omega⟩ : Fin 7)=b := Fin.ext successor
    have step:=Q.step index
    rwa [left,right] at step
  have hit (x : Fin 7) (valid : x=i ∨ x=j ∨ x=k) : G.Adj (Q.vertex x) w.val.val := by
    rcases valid with rfl|rfl|rfl
    · exact first
    · exact second
    exact other
  intro r
  have adjacent:=steps r
  cases a : f r.castSucc with
  | none =>
    cases b : f r.succ with
    | none => exact False.elim (by simpa only [a,b,allowed] using adjacent)
    | some v =>
      simp only [a,b,allowed] at adjacent ⊢
      exact (hit v adjacent).symm
  | some u =>
    cases b : f r.succ with
    | none =>
      simp only [a,b,allowed] at adjacent ⊢
      exact hit u adjacent
    | some v =>
      simp only [a,b,allowed] at adjacent ⊢
      rcases adjacent with next|previous|⟨rfl,different⟩|⟨rfl,different⟩|
        ⟨rfl,different,ordinary⟩|⟨rfl,different,ordinary⟩
      · exact actual u v next
      · exact (actual v u previous).symm
      · exact fullStar v different
      · exact (fullStar u different).symm
      · exact lessStar v different ordinary
      exact (lessStar u different ordinary).symm

#print axioms extend
end Erdos556External.Odd37SixDetourThreeContacts
