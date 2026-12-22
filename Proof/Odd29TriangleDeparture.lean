module
public meta import Lean.PrivateName
import all OddSafeTriangleDeletionWithRoom
import all Odd29CycleOracle
import all Odd29TriangleAdvance
import all Erdos556External.OddAdaptivePathAdvance

namespace Erdos556External.Odd29TriangleDeparture
open SimpleGraph Erdos556.OddWindows GraphBicycles ActualOddBase ActualCoreComponents PathExtension
open TwoPathExtension (degree)

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 5500000

macro "odd29DeletedOrder%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `OddGeneralDeletionMargin
    `Erdos556External.OddGeneralDeletionMargin.deleted_count))
macro "odd29NoTriangle%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `OddGeneralDeletionMargin
    `Erdos556External.OddGeneralDeletionMargin.no_triangle))

def triangle (s : Nat) : Odd29TriangleAdvance.Mode :=
  if Odd29LateRows.thinBand s then
    if s≤121 then .head21 else if s=151 then .paid21 else .narrow21
  else if Odd29LateRows.narrowBand s then .low22
  else if Odd29LateRows.peakBand s then .plain23
  else if Odd29LateRows.paidBand s then .paid25
  else if s+13≤4*Odd29Ramp.minimumDegree 29 s then .wide13 else .wide12

def extra : Odd29TriangleAdvance.Mode → Nat
  | .wide13 | .wide12 => 1
  | _ => 0

private def Budget (s : Nat) : Prop :=
  let d := Odd29Ramp.minimumDegree 29 s
  let t := triangle s
  Odd29TriangleAdvance.stock t≤d-2 ∧
  s+Odd29TriangleAdvance.margin t+5≤4*d+extra t ∧
  Odd29TriangleAdvance.routes t+5=Odd29LateRows.links s ∧
  (extra t=1 → 46≤d)

private instance (s : Nat) : Decidable (Budget s) := by unfold Budget;infer_instance

private theorem checked (s : Fin 234) (lo : 117≤s.val) : Budget s.val := by
  have full : ∀ j : Fin 234,117≤j.val → Budget j.val := by decide +kernel
  exact full s lo

theorem extend {V : Type} [Fintype V] (G : SimpleGraph V) (s : Fin 234)
    (order : Fintype.card V=s.val) (lo : 117≤s.val)
    (short8 : Odd29TriangleAdvance.Short8) (close8 : Odd29TriangleAdvance.Close8)
    (minimum : ∀ v,Odd29Ramp.minimumDegree 29 s.val≤degree G.Adj v)
    (connected : ∀ D : Set V,D.ncard<Odd29LateRows.links s.val → (G.induce Dᶜ).Connected)
    {t p : Nat} (T : OddBase G t) (B : Bicycle T p) (nontriangle : 2≤t)
    (before : p+t+1<59) : Extends B.standardDeleted := by
  classical
  let δ := Odd29Ramp.minimumDegree 29 s.val
  let k := Odd29LateRows.links s.val
  let m := triangle s.val
  obtain ⟨room,dense,width,largest⟩ := checked s lo
  change Odd29TriangleAdvance.stock m≤δ-2 at room
  change s.val+Odd29TriangleAdvance.margin m+5≤4*δ+extra m at dense
  change Odd29TriangleAdvance.routes m+5=k at width
  change extra m=1 → 46≤δ at largest
  let D := T.deleted
  let H := G.induce Dᶜ
  have few : D.ncard≤5 := T.deleted_few
  have baseSize := complement_order D
  have dCount : D.ncard=2*t-1 := odd29DeletedOrder% T
  have small := T.small
  have noTriangle (x y z : V) (xy : G.Adj x y) (xz : G.Adj x z) : ¬G.Adj y z :=
    odd29NoTriangle% G T (by omega) x y z xy xz
  have remain (v : ↥(Dᶜ)) : δ-2≤degree H.Adj v := by
    have old : δ≤degree G.Adj v.val := minimum v.val
    have lost : degree G.Adj v.val≤degree H.Adj v+2 := by
      rcases (show t=2 ∨ t=3 by omega) with rfl|rfl
      · exact OddGeneralDeletionMargin.degree_loss T v
      exact OddSevenCycleLossTwo.degree_loss T v
    omega
  have hereStock : 4*(δ-2)+8=4*δ := by
    have enough : 34≤Odd29TriangleAdvance.stock m := by cases m <;> decide
    omega
  have rawExtra : extra m≤1 := by cases m <;> decide
  by_cases ordinary : Fintype.card ↥(Dᶜ)+Odd29TriangleAdvance.margin m≤4*(δ-2)
  · have linked := CoupledPathComponents.connected_after_deletion G
      (k:=Odd29TriangleAdvance.routes m) (allowance:=5) (fun S few=>connected S (by omega)) D few
    exact Odd29TriangleAdvance.extend H m short8 close8 room ordinary (by omega) remain linked
      (fun x y z xy xz=>noTriangle x.val y.val z.val xy xz) B.standardDeleted B.long (by omega)
  have exactT : t=2 := by omega
  have need : extra m=1 := by omega
  have more : 46≤δ := largest need
  subst t
  let z := T.path.vertex 1
  let a := T.path.vertex 3
  let b := T.path.vertex 4
  have zD : z∈D := ⟨1,by decide,rfl⟩
  have aD : a∈D := ⟨3,by decide,rfl⟩
  have bD : b∈D := ⟨4,by decide,rfl⟩
  have za : z≠a := fun same=>(by decide : (1 : Fin 5)≠3) (T.path.injective same)
  have zb : z≠b := fun same=>(by decide : (1 : Fin 5)≠4) (T.path.injective same)
  have ab : G.Adj a b := T.path.step 3
  let P := B.standardDeleted
  obtain ⟨v,fresh,degreeAfter⟩ := OddSafeTriangleDeletionWithRoom.remove G D (by omega)
    zD aD bD za zb ab noTriangle minimum P (by omega)
  let E : Set ↥(Dᶜ) := {v}
  letI : DecidablePred (fun x : ↥(Dᶜ)=>x∈Eᶜ) := fun x =>
    @Set.decidableCompl _ E x (Classical.propDecidable (x∈E))
  let J := H.induce Eᶜ
  have eCount : E.ncard=1 := Set.ncard_singleton v
  have size := complement_order E
  have prelinked := CoupledPathComponents.connected_after_deletion G
    (k:=Odd29TriangleAdvance.routes m+1) (allowance:=3) (fun S few=>connected S (by omega)) D (by omega)
  have linked := CoupledPathComponents.connected_after_deletion H
    (k:=Odd29TriangleAdvance.routes m) (allowance:=1) (fun S few=>prelinked S (by omega)) E (by omega)
  let Q : Path J.Adj (p+1) :=
    ⟨fun i=>⟨P.vertex i,by
      intro bad
      exact fresh i (Set.mem_singleton_iff.mp bad)⟩,
      fun i j same=>P.injective (congrArg Subtype.val same),fun i=>P.step i⟩
  obtain ⟨q,qLo,qHi,R,start,finish⟩ := Odd29TriangleAdvance.extend J m short8 close8 room
    (by omega) (by omega) (degreeAfter E rfl) linked
    (fun x y z xy xz=>noTriangle x.val.val y.val.val z.val.val xy xz) Q B.long (by omega)
  let U : Path H.Adj (p+q+1) :=
    ⟨fun i=>(R.vertex i).val,
      fun _ _ same=>R.injective (Subtype.ext same),fun i=>R.step i⟩
  exact ⟨q,qLo,qHi,U,congrArg Subtype.val start,congrArg Subtype.val finish⟩

#print axioms extend
end Erdos556External.Odd29TriangleDeparture
