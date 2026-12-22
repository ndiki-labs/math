module
public meta import Lean.PrivateName
import all OddSafeTriangleDeletionWithRoom
import all C39TriangleBook
import all Erdos556External.OddAdaptivePathAdvance

namespace Erdos556External.C39TriangleDeparture
open SimpleGraph Erdos556.OddWindows GraphBicycles ActualOddBase ActualCoreComponents PathExtension
open TwoPathExtension (degree)
open C39TriangleNumbers (extra loss triangle bipartite roof)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 5500000

macro "c39TriangleDeletedCount%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `OddGeneralDeletionMargin
    `Erdos556External.OddGeneralDeletionMargin.deleted_count))
macro "c39TriangleFree%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `OddGeneralDeletionMargin
    `Erdos556External.OddGeneralDeletionMargin.no_triangle))

theorem extend {V : Type} [Fintype V] (G : SimpleGraph V) (s : Fin 154)
    (order : Fintype.card V=s.val) (lo : 77≤s.val)
    (minimum : ∀ v,Odd19Ramp.minimumDegree 19 s.val≤degree G.Adj v)
    (connected : ∀ D : Set V,D.ncard<Odd19LateRows.links s.val → (G.induce Dᶜ).Connected)
    {t p : Nat} (T : OddBase G t) (B : Bicycle T p) (nontriangle : 2≤t)
    (before : p+t+1<39) : Extends B.standardDeleted := by
  classical
  let δ := Odd19Ramp.minimumDegree 19 s.val
  let k := Odd19LateRows.links s.val
  let m := triangle s.val t
  let D := T.deleted
  let H := G.induce Dᶜ
  have dCount : D.ncard=2*t-1 := c39TriangleDeletedCount% T
  have few := T.deleted_few
  have size := complement_order D
  have small := T.small
  have pBound : p≤35 := by omega
  have pRoof : p≤roof t := by unfold roof;omega
  have ready : C39TriangleModes.Supported m (roof t) ∨ C39TriangleNumbers.Low m :=
    C39TriangleBook.seed s lo nontriangle (by omega)
  have raw : 26≤δ ∧ s.val+8≤4*δ := C39TriangleNumbers.stock s lo
  have linkRange : 15≤k := (Odd19LateRows.links_range s.val).1
  have mStock : m.stock=δ-2 := rfl
  have mRoutes : m.routes=k-loss s.val t := rfl
  have mMargin : m.margin=4*δ-s.val+loss s.val t-8 := rfl
  have remains (v : ↥(Dᶜ)) : δ-2≤degree H.Adj v := by
    have old : δ≤degree G.Adj v.val := minimum v.val
    have lost : degree G.Adj v.val≤degree H.Adj v+2 := by
      rcases (show t=2 ∨ t=3 by omega) with rfl|rfl
      · exact OddGeneralDeletionMargin.degree_loss T v
      exact OddSevenCycleLossTwo.degree_loss T v
    omega
  have noTriangle (x y z : V) (xy : G.Adj x y) (xz : G.Adj x z) : ¬G.Adj y z :=
    c39TriangleFree% G T (by omega) x y z xy xz
  have extraCap := C39TriangleNumbers.extra_small s.val
  by_cases saved : t=2 ∧ extra s.val=1
  swap
  · have count : loss s.val t=D.ncard := by
      rw [dCount,loss]
      by_cases same : t=2
      · have zero : extra s.val=0 := by
          by_contra! positive
          exact saved ⟨same,by omega⟩
        simp [same,zero]
      simp [same]
    have linked := CoupledPathComponents.connected_after_deletion G
      (k:=m.routes) (allowance:=D.ncard) (fun S few=>connected S (by omega)) D le_rfl
    exact C39TriangleBook.advance_seed H m ready (by omega) (by omega) (by omega) remains linked
      (fun x y z xy xz=>noTriangle x.val y.val z.val xy xz) B.standardDeleted B.long pBound pRoof
  obtain ⟨rfl,one⟩ := saved
  have lossFour : loss s.val 2=4 := by simp [loss,one]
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
  have reducedSize := complement_order E
  have prelinked := CoupledPathComponents.connected_after_deletion G
    (k:=m.routes+1) (allowance:=3) (fun S few=>connected S (by omega)) D (by omega)
  have linked := CoupledPathComponents.connected_after_deletion H
    (k:=m.routes) (allowance:=1) (fun S few=>prelinked S (by omega)) E (by omega)
  let Q : Path J.Adj (p+1) :=
    ⟨fun i=>⟨P.vertex i,by
      intro bad
      exact fresh i (Set.mem_singleton_iff.mp bad)⟩,
      fun i j same=>P.injective (congrArg Subtype.val same),fun i=>P.step i⟩
  obtain ⟨q,qLo,qHi,R,start,finish⟩ := C39TriangleBook.advance_seed J m ready (by omega)
    (by omega) (by omega) (degreeAfter E rfl) linked
    (fun x y z xy xz=>noTriangle x.val.val y.val.val z.val.val xy xz) Q B.long pBound pRoof
  let U : Path H.Adj (p+q+1) :=
    ⟨fun i=>(R.vertex i).val,fun _ _ same=>R.injective (Subtype.ext same),fun i=>R.step i⟩
  exact ⟨q,qLo,qHi,U,congrArg Subtype.val start,congrArg Subtype.val finish⟩

theorem bipartite_extend {V : Type} [Fintype V] (G : SimpleGraph V) (s : Fin 154)
    (order : Fintype.card V=s.val) (lo : 77≤s.val)
    (minimum : ∀ v,Odd19Ramp.minimumDegree 19 s.val≤degree G.Adj v)
    (connected : ∀ D : Set V,D.ncard<Odd19LateRows.links s.val → (G.induce Dᶜ).Connected)
    (free : ∀ x y z,G.Adj x y → G.Adj x z → ¬G.Adj y z)
    {p : Nat} (P : Path G.Adj (p+1)) (start : 3≤p) (last : p≤35) : Extends P := by
  let δ := Odd19Ramp.minimumDegree 19 s.val
  let m := bipartite s.val
  have raw : 26≤δ ∧ s.val+8≤4*δ := C39TriangleNumbers.stock s lo
  have mStock : m.stock=δ := rfl
  have mMargin : m.margin=4*δ-s.val := rfl
  exact C39TriangleBook.advance G m (C39TriangleBook.bip s lo) (by omega) (by omega) (by omega) minimum
    connected free P start last last

#print axioms extend
#print axioms bipartite_extend
end Erdos556External.C39TriangleDeparture
