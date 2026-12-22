module
public meta import Lean.PrivateName
import all Erdos556External.Even47DetourIncidence

/-! Christian Hissibini, private. Threshold 47, detour lengths three
through six. Both incidence arguments use the actual exterior.
For six edges, choose the better of the two overlapping windows. -/
namespace Erdos556External.Even47ShortDetours

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open Even47DetourIncidence
open scoped Classical BigOperators
set_option autoImplicit false
universe u

macro "shortDetourFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.TwoPathExtension name.getId))

private theorem first_window {V : Type u} [Fintype V] {p q : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (long : 17≤p) (lower : 3≤q) (upper : q≤6) (noStandard : ¬Extends P) :
    ∃ h : Nat,∃ room : h+3≤q,
      fourSum (fun r : Fin 4=>contacts P (firstRows Q h room r))+3*q≤p+19 := by
  by_cases small : q≤5
  · let S := Q.window (D := 3) ⟨0,by omega⟩
    have budget := (shortDetourFact% Erdos556External.TwoPathExtension.family_budget)
      (fun _ _ (edge : G.Adj _ _)=>edge.symm) P S
      (fun i j=>by simpa only [S,Path.window,Nat.zero_add] using
        (apart i ⟨j.val,by have b:=j.isLt;omega⟩)) noStandard
      (firstRows Q 0 lower) (fun r=>r) (fun _ _ eq=>eq) (fun _=>rfl)
    exact ⟨0,lower,by omega⟩
  have six : q=6 := by omega
  subst q
  let c (j : Fin 7) := contacts P (Q.vertex j)
  have total := contacts_total G P Q apart noStandard
  change (∑ j : Fin 7,c j)≤p+6+1 at total
  have sum : (∑ j : Fin 7,c j)=c 0+c 1+c 2+c 3+c 4+c 5+c 6 := by
    have all : (Finset.univ : Finset (Fin 7))={0,1,2,3,4,5,6} := by decide
    simp [all,Nat.add_assoc]
  rw [sum] at total
  have overlap : 2*c 3≤p+2 := BicycleLengthBound.contacts_sparse G P noStandard (Q.vertex 3)
    (fun i=>apart i 3)
  by_cases first : c 0+c 1+c 2+c 3≤p+1
  · exact ⟨0,by decide,by
      change c 0+c 1+c 2+c 3+3*6≤p+19
      omega⟩
  exact ⟨3,by decide,by
    change c 3+c 4+c 5+c 6+3*6≤p+19
    omega⟩

theorem extend {V : Type u} [Fintype V] {p q δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+21≤4*δ)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (long : 17≤p) (lower : 3≤q) (upper : q≤6) : Extends P ∨ OutsideExtension P Q := by
  classical
  by_cases noStandard : ¬Extends P
  · right
    by_contra noDetour
    let T := liftOutside P Q apart
    let Z := Exterior P Q apart
    have noLift : ¬Extends T := ShortWindowDetours.no_lifted_extension P Q apart noDetour
    have symmetric (x y : Outside P) : outsideEdge P x y → outsideEdge P y x := fun edge=>edge.symm
    have irreflexive (x : Outside P) : ¬outsideEdge P x x := fun edge=>G.irrefl edge
    obtain ⟨h,room,budget⟩ := first_window G P Q apart long lower upper noStandard
    let A := firstRows T h room
    let row (r : Fin 4) (z : Z) := G.Adj (A r).val z.val.val
    have pBound : fourSum (fun r=>(contacts P (A r).val))+3*q≤p+19 := budget
    have q_each (r : Fin 4) : contacts Q (A r).val≤q :=
      contacts_at_vertex_bound (fun _ edge=>G.irrefl edge) Q ⟨h+r.val,by have b:=r.isLt;omega⟩
    have qBound : fourSum (fun r=>contacts Q (A r).val)≤4*q := by
      have h0 := q_each 0
      have h1 := q_each 1
      have h2 := q_each 2
      have h3 := q_each 3
      simp only [fourSum]
      omega
    have counted := four_split G minimum P Q apart A
    have order := split_order G P Q apart
    have many : Fintype.card Z+3*(2-1)<
        Fintype.card {z // row 0 z}+Fintype.card {z // row 1 z}+
        Fintype.card {z // row 2 z}+Fintype.card {z // row 3 z} := by
      simp only [fourSum] at counted
      rw [exterior_rows G P Q apart A 0,exterior_rows G P Q apart A 1,
        exterior_rows G P Q apart A 2,exterior_rows G P Q apart A 3] at counted
      change _≤_+_+(Fintype.card {z // row 0 z}+Fintype.card {z // row 1 z}+
        Fintype.card {z // row 2 z}+Fintype.card {z // row 3 z}) at counted
      change Fintype.card V=p+q+2+Fintype.card Z at order
      simp only [fourSum] at pBound qBound
      omega
    obtain ⟨fan⟩ := FourRowNonconsecutive.recruit row 2 (by decide)
      (consecutive_disjoint G P Q apart noDetour h room) many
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
      have bound := (shortDetourFact% Erdos556External.TwoPathExtension.family_budget)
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
    have qBoundB : fourSum (fun r=>contacts Q (B r).val)≤3*q+2 := by
      change contacts Q b.val.val+contacts Q c.val.val+contacts Q (Q.vertex one)+
        contacts Q (Q.vertex two)≤3*q+2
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

end Erdos556External.Even47ShortDetours
