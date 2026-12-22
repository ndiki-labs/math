module
public meta import Lean.PrivateName
import all C64ShortBalance
import all C64ShortRecruit
import all Odd39SixDetour

/-! Christian Hissibini, private. The finite even ramp at margin 18, detour lengths three
through six. Both incidence arguments use the actual exterior.
For six edges, choose the better of the two overlapping windows. -/
namespace Erdos556External.C64ShortDetours

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open Even47DetourIncidence
open scoped Classical BigOperators
set_option autoImplicit false
universe u

macro "short18DetourFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.TwoPathExtension name.getId))

macro "c64PriorSix%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Odd39SixDetour name.getId))

theorem extend {V : Type u} [Fintype V] {p q δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+18≤4*δ)
    (P : Path G.Adj (p+1)) (old : Path G.Adj (q+1)) (oldApart : ∀ i j,P.vertex i≠old.vertex j)
    (long : 14 ≤ p) (lower : 3≤q) (upper : q≤6) : Extends P ∨ OutsideExtension P old := by
  classical
  by_cases noStandard : ¬Extends P
  · right
    by_contra noOldDetour
    obtain ⟨Q,startQ,finishQ,apart,h,room,budget⟩ :=
      C64ShortBalance.balance G P old oldApart long lower upper noStandard
    have noDetour : ¬OutsideExtension P Q := by
      rintro ⟨d,one,two,R,start,finish,fresh⟩
      exact noOldDetour ⟨d,one,two,R,start.trans startQ,finish.trans finishQ,fresh⟩
    let T := liftOutside P Q apart
    let Z := Exterior P Q apart
    have noLift : ¬Extends T := ShortWindowDetours.no_lifted_extension P Q apart noDetour
    have symmetric (x y : Outside P) : outsideEdge P x y → outsideEdge P y x := fun edge=>edge.symm
    have irreflexive (x : Outside P) : ¬outsideEdge P x x := fun edge=>G.irrefl edge
    let A := firstRows T h room
    let row (r : Fin 4) (z : Z) := G.Adj (A r).val z.val.val
    have windowBudget : fourSum (fun r=>contacts P (A r).val)+
        fourSum (fun r=>contacts Q (A r).val)≤p+q+17 := budget
    have counted := four_split G minimum P Q apart A
    have order := split_order G P Q apart
    have many : Fintype.card Z+2<
        Fintype.card {z // row 0 z}+Fintype.card {z // row 1 z}+
        Fintype.card {z // row 2 z}+Fintype.card {z // row 3 z} := by
      simp only [fourSum] at counted
      rw [exterior_rows G P Q apart A 0,exterior_rows G P Q apart A 1,
        exterior_rows G P Q apart A 2,exterior_rows G P Q apart A 3] at counted
      change _≤_+_+(Fintype.card {z // row 0 z}+Fintype.card {z // row 1 z}+
        Fintype.card {z // row 2 z}+Fintype.card {z // row 3 z}) at counted
      change Fintype.card V=p+q+2+Fintype.card Z at order
      simp only [fourSum] at windowBudget
      omega
    obtain ⟨fan⟩ := C64ShortRecruit.recruit G P Q apart noDetour h room many
    let b := fan.vertices 0
    let c := fan.vertices 1
    have distinct : b.val≠c.val := fun same=>(by decide : (0 : Fin 2)≠1)
      (fan.distinct (Subtype.ext same))
    have ordered : fan.first.val<fan.last.val := by have gap:=fan.gap;omega
    have bi : outsideEdge P b.val (A fan.first) := (fan.starts 0).symm
    have bj : outsideEdge P b.val (A fan.last) := (fan.ends 0).symm
    have ci : outsideEdge P c.val (A fan.first) := (fan.starts 1).symm
    have cj : outsideEdge P c.val (A fan.last) := (fan.ends 1).symm
    rcases carrier_or_extension symmetric T h room b.val c.val distinct b.property c.property
      fan.first fan.last ordered bi bj ci cj with ready | carrier
    · exact noLift ready
    obtain ⟨s,short,S,w,injective,physical⟩ := carrier
    let B := gapRows T h (by omega) b.val c.val
    have budgetB : fourSum (fun r=>contacts P (B r).val)≤p+6 := by
      have bound := (short18DetourFact% Erdos556External.TwoPathExtension.family_budget)
        (fun _ _ (edge : G.Adj _ _)=>edge.symm) P (forgetOutside P S)
        (fun i j=>(S.vertex j).property i) noStandard (fun r=>(B r).val) w injective
        (fun r=>congrArg Subtype.val (physical r))
      omega
    have sparseB := BicycleLengthBound.contacts_sparse (GraphPathComponents.outsideGraph G P)
      T noLift b.val b.property
    have sparseC := BicycleLengthBound.contacts_sparse (GraphPathComponents.outsideGraph G P)
      T noLift c.val c.property
    change 2*contacts Q b.val.val≤q+2 at sparseB
    change 2*contacts Q c.val.val≤q+2 at sparseC
    let one : Fin (q+1) := ⟨h+1,by omega⟩
    let two : Fin (q+1) := ⟨h+2,by omega⟩
    have c1 := contacts_at_vertex_bound (fun _ edge=>G.irrefl edge) Q one
    have c2 := contacts_at_vertex_bound (fun _ edge=>G.irrefl edge) Q two
    have qBoundB : fourSum (fun r=>contacts Q (B r).val)≤q+13 := by
      change contacts Q b.val.val+contacts Q c.val.val+contacts Q (Q.vertex one)+
        contacts Q (Q.vertex two)≤q+13
      by_cases smallPath : q≤5
      · omega
      have eq : q=6 := by omega
      subst q
      by_cases rich : 4≤contacts Q b.val.val
      · obtain ⟨a0,a2,a4,a6⟩ := (c64PriorSix% Erdos556External.Odd39SixDetour.four_hits_even)
          G P Q apart noDetour b rich
        have l := (c64PriorSix% Erdos556External.Odd39SixDetour.left_chords_absent)
          G P Q apart noDetour b a0 a2 a4
        have r := (c64PriorSix% Erdos556External.Odd39SixDetour.right_chords_absent)
          G P Q apart noDetour b a2 a4 a6
        have oddBound (i : Fin 7) (odd : i.val%2=1) : contacts Q (Q.vertex i)≤4 := by
          have sites : i=1 ∨ i=3 ∨ i=5 := by omega
          rcases sites with rfl|rfl|rfl
          · exact (c64PriorSix% Erdos556External.Odd39SixDetour.three_missing) G Q 1 3 5
              (by decide) (by decide) (by decide) l.1 l.2
          · exact (c64PriorSix% Erdos556External.Odd39SixDetour.three_missing) G Q 3 1 5
              (by decide) (by decide) (by decide) (fun e=>l.1 e.symm) (fun e=>r.1 e.symm)
          exact (c64PriorSix% Erdos556External.Odd39SixDetour.three_missing) G Q 5 3 1
            (by decide) (by decide) (by decide) r.1 r.2
        by_cases left : (h+1)%2=1
        · have cut : contacts Q (Q.vertex one)≤4 := oddBound one left
          omega
        have cut : contacts Q (Q.vertex two)≤4 := oddBound two (by change (h+2)%2=1; omega)
        omega
      omega
    let rowB (r : Fin 4) (z : Z) := G.Adj (B r).val z.val.val
    have lastCount := four_split G minimum P Q apart B
    have finalSurplus : Fintype.card Z<
        Fintype.card {z // rowB 0 z}+Fintype.card {z // rowB 1 z}+
        Fintype.card {z // rowB 2 z}+Fintype.card {z // rowB 3 z} := by
      simp only [fourSum] at lastCount
      rw [exterior_rows G P Q apart B 0,exterior_rows G P Q apart B 1,
        exterior_rows G P Q apart B 2,exterior_rows G P Q apart B 3] at lastCount
      change _≤_+_+(Fintype.card {z // rowB 0 z}+Fintype.card {z // rowB 1 z}+
        Fintype.card {z // rowB 2 z}+Fintype.card {z // rowB 3 z}) at lastCount
      change Fintype.card V=p+q+2+Fintype.card Z at order
      simp only [fourSum] at budgetB qBoundB
      omega
    obtain ⟨a,d,separate,z,first,last⟩ := one_common_neighbour rowB finalSurplus
    exact noLift (close_fans symmetric irreflexive T h room b.val c.val distinct b.property c.property
      fan.first fan.last ordered bi bj ci cj a d separate z.val z.property first last)
  · exact Or.inl (Classical.byContradiction noStandard)

#print axioms extend

end Erdos556External.C64ShortDetours
