module
public meta import Lean.PrivateName
import all Odd39SixDetour
import all C46StockDoubleFour
import all Odd35SixDetourMixed
import all C46StockSixLow

namespace Erdos556External.C46StockSixDetourGap

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open scoped Classical
set_option autoImplicit false
universe u

macro "six35Prior%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Odd39SixDetour name.getId))

set_option maxHeartbeats 2500000 in
theorem bound {V : Type u} [Fintype V] {p δ h : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (stock : 38≤δ) (roof : p≤43) (margin : Fintype.card V+13≤4*δ)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 7) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (detour : ¬OutsideExtension P Q)
    (whereAt : h=0 ∨ h=3) (b c : Exterior P Q apart) (different : b.val≠c.val)
    (i j one two : Fin 7) (centerOne : one.val=h+1) (centerTwo : two.val=h+2)
    (gap : h ≤ i.val ∧ i.val+1 < j.val ∧ j.val ≤ h+3)
    (bi : G.Adj (Q.vertex i) b.val.val) (bj : G.Adj (Q.vertex j) b.val.val)
    (ci : G.Adj (Q.vertex i) c.val.val) (cj : G.Adj (Q.vertex j) c.val.val) :
    contacts Q b.val.val+contacts Q c.val.val+contacts Q (Q.vertex one)+
      contacts Q (Q.vertex two)≤14 := by
  classical
  let T := liftOutside P Q apart
  have noLift := ShortWindowDetours.no_lifted_extension P Q apart detour
  have symmetric (x y : Outside P) : outsideEdge P x y → outsideEdge P y x := fun edge=>edge.symm
  have sparse (w : Exterior P Q apart) : contacts Q w.val.val≤4 := by
    have small := BicycleLengthBound.contacts_sparse (GraphPathComponents.outsideGraph G P)
      T noLift w.val w.property
    change 2*contacts Q w.val.val≤8 at small
    omega
  have fullEven (w : Exterior P Q apart) (high : 4≤contacts Q w.val.val) :
      ∀ x : Fin 7,x.val%2=0 → G.Adj (Q.vertex x) w.val.val := by
    obtain ⟨e0,e2,e4,e6⟩ := (six35Prior% Erdos556External.Odd39SixDetour.four_hits_even)
      G P Q apart detour w high
    intro x even
    have cases : x=0 ∨ x=2 ∨ x=4 ∨ x=6 := by omega
    rcases cases with rfl|rfl|rfl|rfl <;> symm <;> assumption
  have noNear (w : Exterior P Q apart) (x y : Fin 7)
      (hitX : G.Adj (Q.vertex x) w.val.val) (hitY : G.Adj (Q.vertex y) w.val.val) :
      x.val+1≠y.val := by
    intro step
    exact noLift (CommonNeighborExtension.consecutive symmetric T w.val w.property x y step hitX.symm hitY.symm)
  have oddDenied (w : Exterior P Q apart)
      (even : ∀ k : Fin 7,k.val%2=0→G.Adj (Q.vertex k) w.val.val)
      (k : Fin 7) (odd : k.val%2=1) : ¬G.Adj (Q.vertex k) w.val.val := by
    intro edge
    have cases : k=1 ∨ k=3 ∨ k=5 := by omega
    rcases cases with rfl|rfl|rfl
    · exact noNear w 0 1 (even 0 rfl) edge rfl
    · exact noNear w 2 3 (even 2 rfl) edge rfl
    exact noNear w 4 5 (even 4 rfl) edge rfl
  have bCap := sparse b
  have cCap := sparse c
  have window (x y : Exterior P Q apart) (ne : x.val≠y.val)
      (xi : G.Adj (Q.vertex i) x.val.val) (xj : G.Adj (Q.vertex j) x.val.val)
      (yi : G.Adj (Q.vertex i) y.val.val) (yj : G.Adj (Q.vertex j) y.val.val)
      (high : 4≤contacts Q x.val.val) (low : contacts Q y.val.val≤3)
      (heavy : 14<contacts Q x.val.val+contacts Q y.val.val+
        contacts Q (Q.vertex one)+contacts Q (Q.vertex two)) : False := by
    have even := fullEven x high
    have hitEven (k : Fin 7) (edge : G.Adj (Q.vertex k) x.val.val) : k.val%2=0 := by
      by_contra missing
      exact oddDenied x even k (by omega) edge
    have iEven := hitEven i xi
    have jEven := hitEven j xj
    obtain ⟨lowI,apartIJ,highJ⟩ := gap
    rcases whereAt with left|right
    · have iEq : i=0 := Fin.ext (by omega)
      have jEq : j=2 := Fin.ext (by omega)
      have oneEq : one=1 := Fin.ext (by omega)
      have twoEq : two=2 := Fin.ext (by omega)
      rw [oneEq,twoEq] at heavy
      exact Odd35SixDetourMixed.exclude_left G minimum margin P Q apart standard detour x y
        ne even (iEq ▸ yi) (jEq ▸ yj) low heavy
    have iEq : i=4 := Fin.ext (by omega)
    have jEq : j=6 := Fin.ext (by omega)
    have oneEq : one=4 := Fin.ext (by omega)
    have twoEq : two=5 := Fin.ext (by omega)
    rw [oneEq,twoEq] at heavy
    exact Odd35SixDetourMixed.exclude_right G minimum margin P Q apart standard detour x y
      ne even (iEq ▸ yi) (jEq ▸ yj) low heavy
  by_contra! heavy
  by_cases bHigh : 4≤contacts Q b.val.val
  · by_cases cHigh : 4≤contacts Q c.val.val
    · exact C46StockDoubleFour.exclude G minimum stock roof margin P Q apart standard detour b c
        (fun same=>different (congrArg Subtype.val same)) (fullEven b bHigh) (fullEven c cHigh) bCap cCap
    exact window b c different bi bj ci cj bHigh (by omega) heavy
  by_cases cHigh : 4≤contacts Q c.val.val
  · exact window c b different.symm ci cj bi bj cHigh (by omega) (by omega)
  have room : h+3≤6 := by rcases whereAt with rfl|rfl <;> decide
  have oneEq : one=(⟨h+1,by omega⟩ : Fin 7) := Fin.ext centerOne
  have twoEq : two=(⟨h+2,by omega⟩ : Fin 7) := Fin.ext centerTwo
  exact C46StockSixLow.exclude G minimum margin stock P Q apart standard detour
    room whereAt b c
    (fun same=>different (congrArg Subtype.val same)) i j gap bi bj ci cj (by omega) (by omega) (by simpa only [←oneEq,←twoEq] using heavy)

#print axioms bound
end Erdos556External.C46StockSixDetourGap
