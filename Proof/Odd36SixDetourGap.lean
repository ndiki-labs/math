module
public meta import Lean.PrivateName
import all Odd39SixDetour
import all Odd36EvenFanGain
import all Odd36SixDetourMixed
import all Odd36SixLow

namespace Erdos556External.Odd36SixDetourGap

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open scoped Classical
set_option autoImplicit false
universe u

macro "six36Prior%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Odd39SixDetour name.getId))

set_option maxHeartbeats 2500000 in
theorem bound {V : Type u} [Fintype V] {p δ h : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+14≤4*δ)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 7) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (detour : ¬OutsideExtension P Q)
    (whereAt : h=0 ∨ h=3) (b c : Exterior P Q apart) (different : b.val≠c.val)
    (i j one two : Fin 7) (centerOne : one.val=h+1) (centerTwo : two.val=h+2)
    (gap : h ≤ i.val ∧ i.val+1 < j.val ∧ j.val ≤ h+3)
    (bi : G.Adj (Q.vertex i) b.val.val) (bj : G.Adj (Q.vertex j) b.val.val)
    (ci : G.Adj (Q.vertex i) c.val.val) (cj : G.Adj (Q.vertex j) c.val.val) :
    contacts Q b.val.val+contacts Q c.val.val+contacts Q (Q.vertex one)+
      contacts Q (Q.vertex two)≤15 := by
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
    obtain ⟨e0,e2,e4,e6⟩ := (six36Prior% Erdos556External.Odd39SixDetour.four_hits_even)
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
      (heavy : 15<contacts Q x.val.val+contacts Q y.val.val+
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
      exact Odd36SixDetourMixed.exclude_left G minimum margin P Q apart standard detour x y
        ne even (iEq ▸ yi) (jEq ▸ yj) low heavy
    have iEq : i=4 := Fin.ext (by omega)
    have jEq : j=6 := Fin.ext (by omega)
    have oneEq : one=4 := Fin.ext (by omega)
    have twoEq : two=5 := Fin.ext (by omega)
    rw [oneEq,twoEq] at heavy
    exact Odd36SixDetourMixed.exclude_right G minimum margin P Q apart standard detour x y
      ne even (iEq ▸ yi) (jEq ▸ yj) low heavy
  by_contra! heavy
  by_cases bHigh : 4≤contacts Q b.val.val
  · by_cases cHigh : 4≤contacts Q c.val.val
    · have evenB := fullEven b bHigh
      have evenC := fullEven c cHigh
      have left := (six36Prior% Erdos556External.Odd39SixDetour.left_chords_absent) G P Q apart detour b
        (evenB 0 rfl).symm (evenB 2 rfl).symm (evenB 4 rfl).symm
      have right := (six36Prior% Erdos556External.Odd39SixDetour.right_chords_absent) G P Q apart detour b
        (evenB 2 rfl).symm (evenB 4 rfl).symm (evenB 6 rfl).symm
      have v1 := (six36Prior% Erdos556External.Odd39SixDetour.three_missing) G Q 1 3 5
        (by decide) (by decide) (by decide) left.1 left.2
      have v3 := (six36Prior% Erdos556External.Odd39SixDetour.three_missing) G Q 3 1 5
        (by decide) (by decide) (by decide) (fun edge=>left.1 edge.symm) (fun edge=>right.1 edge.symm)
      exact Odd36EvenFanGain.exclude G minimum margin P Q apart standard detour b c
        (fun same=>different (congrArg Subtype.val same)) evenB evenC v1 v3 bCap cCap
        (oddDenied b evenB 1 rfl) (oddDenied c evenC 1 rfl)
        (oddDenied b evenB 3 rfl) (oddDenied c evenC 3 rfl)
    exact window b c different bi bj ci cj bHigh (by omega) heavy
  by_cases cHigh : 4≤contacts Q c.val.val
  · exact window c b different.symm ci cj bi bj cHigh (by omega) (by omega)
  obtain ⟨lowI,apartIJ,highJ⟩ := gap
  rcases whereAt with left|right
  · have oneEq : one=1 := Fin.ext (by omega)
    have twoEq : two=2 := Fin.ext (by omega)
    rw [oneEq,twoEq] at heavy
    exact Odd36SixLow.exclude_left G minimum margin P Q apart standard detour b c different
      i j ⟨apartIJ,by omega⟩ bi bj ci cj (by omega) (by omega) heavy
  have oneEq : one=4 := Fin.ext (by omega)
  have twoEq : two=5 := Fin.ext (by omega)
  rw [oneEq,twoEq] at heavy
  exact Odd36SixLow.exclude_right G minimum margin P Q apart standard detour b c different
    i j ⟨by omega,apartIJ⟩ bi bj ci cj (by omega) (by omega) heavy

#print axioms bound
end Erdos556External.Odd36SixDetourGap
