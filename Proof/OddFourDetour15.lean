module
public meta import Lean.PrivateName
import all Erdos556External.Even47DetourIncidence
import all OddFourWindowCharges

/-! Christian Hissibini, private. The equality case of the four-edge
detour at surplus 17, used for the odd ramp starting at m=70. -/
namespace Erdos556External.OddFourDetour15

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1600000
universe u

macro "odd70DetourFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.TwoPathExtension name.getId))

theorem recruit_two {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+15≤4*δ)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (4+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (detour : ¬OutsideExtension P Q) :
    Nonempty (FourRowNonconsecutive.Witnesses
      (fun (i : Fin 4) (z : Exterior P Q apart)=>G.Adj (Q.vertex (i.castAdd 1)) z.val.val) 2) := by
  classical
  let T := liftOutside P Q apart
  let Z := Exterior P Q apart
  let A := firstRows T 0 (by decide : 0+3≤4)
  let row (r : Fin 4) (z : Z) := G.Adj (Q.vertex (r.castAdd 1)) z.val.val
  let count (r : Fin 4) := contacts Q (Q.vertex (r.castAdd 1))
  let E := T.window (D:=3) ⟨0,by decide⟩
  have pBound : fourSum (fun r=>contacts P (A r).val)≤p+4 := by
    exact (odd70DetourFact% Erdos556External.TwoPathExtension.family_budget)
      (fun _ _ e=>e.symm) P (forgetOutside P E) (fun i j=>(E.vertex j).property i) standard
      (fun r=>(A r).val) id (fun _ _ eq=>eq) (fun _=>rfl)
  have total := four_split G minimum P Q apart A
  unfold fourSum at total pBound
  dsimp only at total pBound
  rw [exterior_rows G P Q apart A 0,exterior_rows G P Q apart A 1,
    exterior_rows G P Q apart A 2,exterior_rows G P Q apart A 3] at total
  let neighbors := Fintype.card {z // row 0 z}+Fintype.card {z // row 1 z}+
    Fintype.card {z // row 2 z}+Fintype.card {z // row 3 z}
  change 4*δ≤_+(count 0+count 1+count 2+count 3)+neighbors at total
  have n := split_order G P Q apart
  change Fintype.card V=p+4+2+Fintype.card Z at n
  have checked : Fintype.card Z+4*4+3*(2-1)<
      fourSum (fun r=>contacts Q (A r).val)+neighbors+3 := by
    unfold fourSum
    change Fintype.card Z+4*4+3*(2-1)<count 0+count 1+count 2+count 3+neighbors+3
    omega
  have found := OddFourWindowCharges.recruit G P Q apart detour (by decide) (by decide) 0 (by decide) checked
  have index (r : Fin 4) : (firstRows T 0 (by decide) r).val=Q.vertex (r.castAdd 1) :=
    congrArg Q.vertex (Fin.ext (Nat.zero_add _))
  change Nonempty (FourRowNonconsecutive.Witnesses (fun (r : Fin 4) (z : Z)=>G.Adj (A r).val z.val.val) 2) at found
  simpa only [A,index] using found

theorem extend {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+15≤4*δ)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (4+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j) :
    Extends P ∨ OutsideExtension P Q := by
  classical
  by_cases noStandard : ¬Extends P
  · right
    by_contra noDetour
    let q := 4
    let h := 0
    have room : h+3≤q := by decide
    let T := liftOutside P Q apart
    let Z := Exterior P Q apart
    let A := firstRows T h room
    have noLift := ShortWindowDetours.no_lifted_extension P Q apart noDetour
    have symmetric (x y : Outside P) : outsideEdge P x y → outsideEdge P y x := fun edge=>edge.symm
    have irreflexive (x : Outside P) : ¬outsideEdge P x x := fun edge=>G.irrefl edge
    obtain ⟨fan⟩ := recruit_two G minimum margin P Q apart noStandard noDetour
    let b := fan.vertices 0
    let c := fan.vertices 1
    have distinct : b.val≠c.val := fun same=>(by decide : (0 : Fin 2)≠1)
      (fan.distinct (Subtype.ext same))
    have ordered : fan.first.val<fan.last.val := by have gap:=fan.gap;omega
    have physicalA (r : Fin 4) : (A r).val=Q.vertex (r.castAdd 1) := by
      change Q.vertex ⟨h+r.val,by have := r.isLt;omega⟩=Q.vertex (r.castAdd 1)
      exact congrArg Q.vertex (Fin.ext (Nat.zero_add _))
    have bi : outsideEdge P b.val (A fan.first) := by
      change G.Adj b.val.val (A fan.first).val
      rw [physicalA]
      exact (fan.starts 0).symm
    have bj : outsideEdge P b.val (A fan.last) := by
      change G.Adj b.val.val (A fan.last).val
      rw [physicalA]
      exact (fan.ends 0).symm
    have ci : outsideEdge P c.val (A fan.first) := by
      change G.Adj c.val.val (A fan.first).val
      rw [physicalA]
      exact (fan.starts 1).symm
    have cj : outsideEdge P c.val (A fan.last) := by
      change G.Adj c.val.val (A fan.last).val
      rw [physicalA]
      exact (fan.ends 1).symm
    rcases carrier_or_extension symmetric T h room b.val c.val distinct b.property c.property
      fan.first fan.last ordered bi bj ci cj with ready | carrier
    · exact noLift ready
    obtain ⟨s,short,S,w,injective,physical⟩ := carrier
    let B := gapRows T h (by omega) b.val c.val
    have budgetB : fourSum (fun r=>contacts P (B r).val)≤p+6 := by
      have bound := (odd70DetourFact% Erdos556External.TwoPathExtension.family_budget)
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
    have order := split_order G P Q apart
    let rowB (r : Fin 4) (z : Z) := G.Adj (B r).val z.val.val
    have lastCount := four_split G minimum P Q apart B
    dsimp only [q,h] at budgetB qBoundB order lastCount
    have finalSurplus : Fintype.card Z<
        Fintype.card {z // rowB 0 z}+Fintype.card {z // rowB 1 z}+
        Fintype.card {z // rowB 2 z}+Fintype.card {z // rowB 3 z} := by
      unfold fourSum at lastCount
      dsimp only at lastCount
      rw [exterior_rows G P Q apart B 0,exterior_rows G P Q apart B 1,
        exterior_rows G P Q apart B 2,exterior_rows G P Q apart B 3] at lastCount
      change _≤_+_+(Fintype.card {z // rowB 0 z}+Fintype.card {z // rowB 1 z}+
        Fintype.card {z // rowB 2 z}+Fintype.card {z // rowB 3 z}) at lastCount
      change Fintype.card V=p+q+2+Fintype.card Z at order
      unfold fourSum at budgetB qBoundB
      dsimp only at budgetB qBoundB
      dsimp only [q] at order
      omega
    obtain ⟨a,d,separate,z,first,last⟩ := one_common_neighbour rowB finalSurplus
    exact noLift (close_fans symmetric irreflexive T h room b.val c.val distinct b.property c.property
      fan.first fan.last ordered bi bj ci cj a d separate z.val z.property first last)
  · exact Or.inl (Classical.byContradiction noStandard)


#check extend
#print axioms extend
end Erdos556External.OddFourDetour15
