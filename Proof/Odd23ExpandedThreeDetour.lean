module
public meta import Lean.PrivateName
import all Odd23ExpandedThreeDetourSplit
import all C38ThreeFanExecute
import all Even20Q3FanData6
import all Odd31ThreeDetour10

namespace Erdos556External.Odd23ExpandedThreeDetour
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open Odd35LowPattern Odd34FanData Odd31ThreeFanData
open scoped Classical
set_option autoImplicit false
universe u

macro "c38ThreeHistorical%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Odd31ThreeDetour10 name.getId))

theorem extend {V : Type u} [Fintype V] {p δ surplus links : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+surplus≤4*δ) (six : 6≤surplus)
    (floor : 30≤δ) (more : δ<37 → 9≤surplus) (stock : 39≤δ+surplus)
    (border : surplus=6 → 36≤δ) (payment : 30≤links+surplus) (long : 14≤p) (roof : p≤44)
    (connected : ∀ D : Set V,D.ncard<links → (G.induce Dᶜ).Connected)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 4) (apart : ∀ i j,P.vertex i≠Q.vertex j) :
    Extends P ∨ OutsideExtension P Q := by
  classical
  by_cases noStandard : ¬Extends P
  · right
    by_contra noDetour
    obtain ⟨fan⟩ := Odd23ExpandedThreeDetourSplit.split G minimum margin six long floor more stock border payment roof P Q apart connected noStandard noDetour
    let b := fan.vertices 0
    let c := fan.vertices 1
    have distinct : b≠c := fun same=>(by decide : (0 : Fin 2)≠1) (fan.distinct same)
    let T := liftOutside P Q apart
    have noLift := ShortWindowDetours.no_lifted_extension P Q apart noDetour
    have sparse (z : Exterior P Q apart) : contacts Q z.val.val≤2 := by
      have degree := BicycleLengthBound.contacts_sparse (GraphPathComponents.outsideGraph G P)
        T noLift z.val z.property
      change 2*contacts Q z.val.val≤5 at degree
      omega
    have separation : fan.first≠fan.last := fun same=>by have gap := fan.gap; rw [same] at gap; omega
    have inRange : 0 ≤ fan.first.val ∧ fan.first.val+1<fan.last.val ∧ fan.last.val≤0+3 := by
      have gap := fan.gap
      have high := fan.last.isLt
      omega
    obtain ⟨mode,first,last⟩ :=
      Odd35LowWitness.classify_ends (by decide : 0+3≤3) fan.first fan.last inRange
    have first' : (ends (q:=3) 0 mode).1=fan.first := first
    have last' : (ends (q:=3) 0 mode).2=fan.last := last
    have bLinks (r : Fin 4) : (r=(ends (q:=3) 0 mode).1 ∨ r=(ends (q:=3) 0 mode).2) ↔
        G.Adj (Q.vertex r) b.val.val := by
      rw [first',last']
      exact (c38ThreeHistorical% Erdos556External.Odd31ThreeDetour10.fan_links) G Q _ _ _
        separation (fan.starts 0) (fan.ends 0) (sparse b) r
    have cLinks (r : Fin 4) : (r=(ends (q:=3) 0 mode).1 ∨ r=(ends (q:=3) 0 mode).2) ↔
        G.Adj (Q.vertex r) c.val.val := by
      rw [first',last']
      exact (c38ThreeHistorical% Erdos556External.Odd31ThreeDetour10.fan_links) G Q _ _ _
        separation (fan.starts 1) (fan.ends 1) (sparse c) r
    let a := decide (G.Adj (Q.vertex 0) (Q.vertex 2))
    let d := decide (G.Adj (Q.vertex 1) (Q.vertex 3))
    let e := decide (G.Adj (Q.vertex 0) (Q.vertex 3))
    let f := decide (G.Adj b.val.val c.val.val)
    have aLink : a=true ↔ G.Adj (Q.vertex 0) (Q.vertex 2) := Iff.of_eq decide_eq_true_eq
    have dLink : d=true ↔ G.Adj (Q.vertex 1) (Q.vertex 3) := Iff.of_eq decide_eq_true_eq
    have eLink : e=true ↔ G.Adj (Q.vertex 0) (Q.vertex 3) := Iff.of_eq decide_eq_true_eq
    have fLink : f=true ↔ G.Adj b.val.val c.val.val := Iff.of_eq decide_eq_true_eq
    exact C38ThreeFanExecute.exclude G minimum margin six stock long P Q apart noStandard noDetour b c
      distinct _ ((c38ThreeHistorical% Erdos556External.Odd31ThreeDetour10.guarded_edges)
        G P Q apart b c mode bLinks cLinks a d e f aLink dLink eLink fLink)
      (Even20Q3FanData6.choose mode a d e f)
  · exact Or.inl (Classical.byContradiction noStandard)

#print axioms extend
end Erdos556External.Odd23ExpandedThreeDetour
