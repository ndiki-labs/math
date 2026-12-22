module
public meta import Lean.PrivateName
import all Odd34FanData
import all Odd39SixDetour
import all Odd35LowWitness

namespace Erdos556External.Odd34FanWitness
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open Odd35LowPattern Odd34FanData
set_option autoImplicit false
universe u

macro "priorSixFan%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Odd39SixDetour name.getId))

theorem weak {V : Type u} {p q : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (detour : ¬OutsideExtension P Q) (w : Exterior P Q apart) (i j : Core q) (ne : i≠j)
    (first : G.Adj (Q.vertex i) w.val.val) (last : G.Adj (Q.vertex j) w.val.val)
    (cap : contacts Q w.val.val≤3) :
    ∃ a : Option (Option (Core q)), noCollision i j a=true ∧ contacts Q w.val.val=count a ∧
      (∀ k,back a i j k=true ↔ G.Adj (Q.vertex k) w.val.val) ∧ (a=none → 4≤contacts Q w.val.val) := by
  obtain ⟨a,pair,deg,adj⟩ := Odd35LowWitness.exact_contacts G P Q apart detour w i j ne first last cap
  exact ⟨some a,pair,deg,adj,fun h=>by cases h⟩

theorem six {V : Type u} [Fintype V] {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 7) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (detour : ¬OutsideExtension P Q) (w : Exterior P Q apart) (i j : Core 6) (ne : i≠j)
    (first : G.Adj (Q.vertex i) w.val.val) (last : G.Adj (Q.vertex j) w.val.val) :
    ∃ a : Option (Option (Core 6)), noCollision i j a=true ∧ contacts Q w.val.val=count a ∧
      (∀ k,back a i j k=true ↔ G.Adj (Q.vertex k) w.val.val) ∧ (a=none → 4≤contacts Q w.val.val) := by
  classical
  by_cases rich : 4≤contacts Q w.val.val
  · let T := liftOutside P Q apart
    have noLift := ShortWindowDetours.no_lifted_extension P Q apart detour
    have cap := BicycleLengthBound.contacts_sparse (GraphPathComponents.outsideGraph G P) T noLift w.val w.property
    change 2*contacts Q w.val.val≤8 at cap
    obtain ⟨zero,two,four,finish⟩ := (priorSixFan% Erdos556External.Odd39SixDetour.four_hits_even)
      G P Q apart detour w rich
    have picks (k : Fin 7) : k.val%2=0 ↔ G.Adj (Q.vertex k) w.val.val := by
      constructor
      · intro even
        have cases : k=0 ∨ k=2 ∨ k=4 ∨ k=6 := by omega
        rcases cases with rfl|rfl|rfl|rfl
        · exact zero.symm
        · exact two.symm
        · exact four.symm
        exact finish.symm
      intro edge
      by_contra! noEven
      have cases : k=1 ∨ k=3 ∨ k=5 := by omega
      rcases cases with rfl|rfl|rfl
      · exact noLift (CommonNeighborExtension.consecutive (fun _ _ e=>e.symm) T w.val w.property
          0 1 rfl zero edge.symm)
      · exact noLift (CommonNeighborExtension.consecutive (fun _ _ e=>e.symm) T w.val w.property
          2 3 rfl two edge.symm)
      exact noLift (CommonNeighborExtension.consecutive (fun _ _ e=>e.symm) T w.val w.property
        4 5 rfl four edge.symm)
    refine ⟨none,?_,?_,?_,fun _=>rich⟩
    · exact decide_eq_true ⟨rfl,(picks i).mpr first,(picks j).mpr last⟩
    · change contacts Q w.val.val=4
      omega
    intro k
    simpa [back] using picks k
  exact weak G P Q apart detour w i j ne first last (by omega)

theorem noOddChords {V : Type u} [Fintype V] {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 7) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (detour : ¬OutsideExtension P Q) (w : Exterior P Q apart) (rich : 4≤contacts Q w.val.val) :
    ¬G.Adj (Q.vertex 1) (Q.vertex 3) ∧ ¬G.Adj (Q.vertex 1) (Q.vertex 5) ∧
      ¬G.Adj (Q.vertex 3) (Q.vertex 5) := by
  obtain ⟨zero,two,four,finish⟩ := (priorSixFan% Erdos556External.Odd39SixDetour.four_hits_even)
    G P Q apart detour w rich
  obtain ⟨a,b⟩ := (priorSixFan% Erdos556External.Odd39SixDetour.left_chords_absent)
    G P Q apart detour w zero two four
  obtain ⟨c,_⟩ := (priorSixFan% Erdos556External.Odd39SixDetour.right_chords_absent)
    G P Q apart detour w two four finish
  exact ⟨a,b,fun e=>c e.symm⟩

#print axioms six
end Erdos556External.Odd34FanWitness
