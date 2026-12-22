module
public meta import Lean.PrivateName
import all C24ThreeDetourSplit
import all C24ThreeMixed
import all Odd31ThreeDetour10

namespace Erdos556External.C24ThreeDetourTransport
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open Odd35LowPattern Odd34FanData Odd31ThreeFanData
open scoped Classical
set_option autoImplicit false
universe u

macro "c34ThreeHistorical%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Odd31ThreeDetour10 name.getId))

theorem extend {V : Type u} [Fintype V] {p δ surplus links : Nat} (G : SimpleGraph V)
    (doubles : ∀ mode a b c d,C24Q3FanExecute.Choice.{u} (Odd31ThreeFanData.routeEdges mode a b c d))
    (mixedCases : ∀ mirror wing rim joined,C24Q3FanExecute.Choice.{u} (C24Q3FanExecute.mixedEdges mirror wing rim joined))
    (minimum : ∀ x,δ ≤ degree G.Adj x) (margin : Fintype.card V+surplus≤4*δ) (one : 1 ≤ surplus)
    (degreeFloor : 17≤δ) (stock : 21≤δ+surplus)
    (payment : 15≤links+surplus) (long : 16 ≤ p) (roof : p≤21)
    (connected : ∀ D : Set V,D.ncard < links → (G.induce Dᶜ).Connected)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 4) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (i j : Fin (p+1)) (gap : i.val+8 ≤ j.val) (narrow : surplus≤2 → j.val ≤ i.val+8)
    (enter : G.Adj (P.vertex i) (Q.vertex 0)) (leave : G.Adj (Q.vertex 3) (P.vertex j)) :
    Extends P ∨ OutsideExtension P Q := by
  classical
  have anchors (small : surplus≤2) : ∃ a b : Fin (p+1),a.val+8=b.val ∧
      G.Adj (Q.vertex 0) (P.vertex a) ∧ G.Adj (Q.vertex 3) (P.vertex b) := by
    exact ⟨i,j,Nat.le_antisymm gap (narrow small),enter.symm,leave⟩
  by_cases noStandard : ¬Extends P
  · right
    by_contra noDetour
    have mixed : C24ThreeDetourSplit.MixedExclusion G P Q apart := by
      intro b c different mirror wing rim aLink dLink eLink b0 b2 c0 c3
      exact C24ThreeMixed.exclude G minimum margin one stock long roof P Q apart noStandard noDetour anchors mixedCases
        b c different mirror wing rim
        (by cases mirror <;> simp_all) (by cases mirror <;> simp_all)
        eLink.symm b0 b2 c0 c3
    obtain ⟨fan⟩ := C24ThreeDetourSplit.split G minimum margin one long degreeFloor stock payment roof P Q apart connected
      noStandard noDetour mixed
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
    have inRange : 0 ≤ fan.first.val ∧ fan.first.val+1 < fan.last.val ∧ fan.last.val≤0+3 := by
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
      exact (c34ThreeHistorical% Erdos556External.Odd31ThreeDetour10.fan_links) G Q _ _ _
        separation (fan.starts 0) (fan.ends 0) (sparse b) r
    have cLinks (r : Fin 4) : (r=(ends (q:=3) 0 mode).1 ∨ r=(ends (q:=3) 0 mode).2) ↔
        G.Adj (Q.vertex r) c.val.val := by
      rw [first',last']
      exact (c34ThreeHistorical% Erdos556External.Odd31ThreeDetour10.fan_links) G Q _ _ _
        separation (fan.starts 1) (fan.ends 1) (sparse c) r
    let a := decide (G.Adj (Q.vertex 0) (Q.vertex 2))
    let d := decide (G.Adj (Q.vertex 1) (Q.vertex 3))
    let e := decide (G.Adj (Q.vertex 0) (Q.vertex 3))
    let f := decide (G.Adj b.val.val c.val.val)
    have aLink : a=true ↔ G.Adj (Q.vertex 0) (Q.vertex 2) := Iff.of_eq decide_eq_true_eq
    have dLink : d=true ↔ G.Adj (Q.vertex 1) (Q.vertex 3) := Iff.of_eq decide_eq_true_eq
    have eLink : e=true ↔ G.Adj (Q.vertex 0) (Q.vertex 3) := Iff.of_eq decide_eq_true_eq
    have fLink : f=true ↔ G.Adj b.val.val c.val.val := Iff.of_eq decide_eq_true_eq
    exact C24Q3FanExecute.exclude G minimum margin one stock long roof P Q apart noStandard noDetour anchors b c
      distinct _ ((c34ThreeHistorical% Erdos556External.Odd31ThreeDetour10.guarded_edges)
        G P Q apart b c mode bLinks cLinks a d e f aLink dLink eLink fLink)
      (doubles mode a d e f)
  · exact Or.inl (Classical.byContradiction noStandard)

#print axioms extend
end Erdos556External.C24ThreeDetourTransport
