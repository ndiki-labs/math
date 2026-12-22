module
public meta import Lean.PrivateName
import all C35Shortening
import all C35TriangleTests
import all OddShortFan
import all C35Basis
import all OddSafeTriangleDeletionWithRoom
import all Erdos556External.OddAdaptivePathAdvance

-- C35TriangleWeak
section
namespace Erdos556External.C35TriangleWeak
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open Odd22TriangleAdvance (Mode hits span cell)
set_option autoImplicit false
set_option maxRecDepth 32768

private def mode : Mode := ⟨21,30,4⟩

private def geometry (p : Nat) : Prop :=
  6≤hits mode p ∧ 8≤span mode p ∧
    EvenCyclicDepartureCapacity.blockCapacity p (span mode p)<hits mode p ∧
    p+5≤4*(mode.stock-hits mode p)

private instance (p : Nat) : Decidable (geometry p) := by unfold geometry;infer_instance

private theorem paths (p : Nat) (lower : 11≤p) (upper : p≤31) :
    geometry p ∧ ((List.range (span mode p-8)).all (fun i=>cell mode p (7+i)))=true := by
  have tested : ∀ i : Fin 32,11 ≤ i.val →
      geometry i.val ∧ ((List.range (span mode i.val-8)).all (fun j=>cell mode i.val (7+j)))=true := by
    decide +kernel
  exact tested ⟨p,by omega⟩ lower

theorem extend {V : Type} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (stock : 30≤δ) (dense : Fintype.card V+4≤4*δ) (ambient : 49≤Fintype.card V)
    (minimum : ∀ v,δ≤degree G.Adj v)
    (connected : ∀ D : Set V,D.ncard<21 → (G.induce Dᶜ).Connected)
    (free : ∀ x y z,G.Adj x y→G.Adj x z→¬G.Adj y z)
    (P : Path G.Adj (p+1)) (small : 3≤p) (large : p≤31) : Extends P := by
  by_cases short : p≤10
  · exact OddShortFan.extend (margin:=4) G minimum (by omega) (by omega) dense
      (by omega) connected P small
  obtain ⟨numerical,cells⟩ := paths p (by omega) large
  refine C35TriangleAdvance.through_route G mode (by decide) stock dense ambient minimum connected free P small (by omega)
    numerical cells ?_
  intro q qLong Q apart longer i j far near enter leave
  exact C35TriangleClose.close4 G minimum dense stock large (by omega) (by omega) free qLong P Q apart
    longer i j far near enter leave

#print axioms extend
end Erdos556External.C35TriangleWeak
end

-- C35TriangleNumbers
section
namespace Erdos556External.C35TriangleNumbers
open Odd22TriangleAdvance
set_option autoImplicit false
set_option maxRecDepth 32768

def extra (s : Nat) : Nat :=
  if [86, 91, 95, 99, 103, 104, 107, 109, 111, 115, 124, 128, 132, 136].contains s then 1 else 0

theorem extra_small (s : Nat) : extra s≤1 := by
  unfold extra
  split_ifs <;> omega

def loss (s t : Nat) : Nat := 2*t-1+(if t=2 then extra s else 0)

def triangle (s t : Nat) : Mode :=
  let d := Odd17Ramp.minimumDegree 17 s
  let lost := loss s t
  ⟨Odd17LateRows.links s-lost,d-2,4*d-s+lost-8⟩

def bipartite (s : Nat) : Mode :=
  let d := Odd17Ramp.minimumDegree 17 s
  ⟨Odd17LateRows.links s,d,4*d-s⟩

def roof (t : Nat) : Nat := 33-t

def Low (mode : Mode) : Prop :=
  21≤mode.routes ∧ 30≤mode.stock ∧ 4≤mode.margin

instance (mode : Mode) : Decidable (Low mode) := by unfold Low;infer_instance

theorem stock (s : Fin 138) (lo : 69≤s.val) :
    25≤Odd17Ramp.minimumDegree 17 s.val ∧ s.val+8≤4*(Odd17Ramp.minimumDegree 17 s.val) := by
  have all : ∀ s : Fin 138,69≤s.val →
      25≤Odd17Ramp.minimumDegree 17 s.val ∧ s.val+8≤4*(Odd17Ramp.minimumDegree 17 s.val) := by
    decide +kernel
  exact all s lo

#print axioms stock
end Erdos556External.C35TriangleNumbers
end

-- C35TriangleBook
section
namespace Erdos556External.C35TriangleBook
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open Odd22TriangleAdvance (Mode)
open C35TriangleNumbers C35TriangleModes
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def tests (s : Nat) : Bool :=
  (possible (triangle s 2) 31 || decide (Low (triangle s 2))) &&
    possible (triangle s 3) 30 && possible (bipartite s) 31

private theorem all_orders (s : Fin 138) (lo : 69≤s.val) : tests s.val=true := by
  have tables : ∀ j : Fin 138,69≤j.val → tests j.val=true := by decide +kernel
  exact tables s lo

theorem seed (s : Fin 138) (lo : 69≤s.val) {t : Nat} (tLo : 2≤t) (tHi : t≤3) :
    Supported (triangle s.val t) (roof t) ∨ Low (triangle s.val t) := by
  obtain ⟨both,_⟩ := Bool.and_eq_true_iff.mp (all_orders s lo)
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp both
  rcases (show t=2 ∨ t=3 by omega) with rfl|rfl
  · exact (Bool.or_eq_true_iff.mp a).elim (fun old=>Or.inl (supported _ 31 old))
      (fun new=>Or.inr (of_decide_eq_true new))
  exact Or.inl (supported _ 30 b)

theorem bip (s : Fin 138) (lo : 69≤s.val) : Supported (bipartite s.val) 31 :=
  supported _ 31 (Bool.and_eq_true_iff.mp (all_orders s lo)).2

theorem advance {V : Type} [Fintype V] {p δ needed : Nat} (G : SimpleGraph V) (actual : Mode)
    (approved : Supported actual needed) (stock : actual.stock≤δ)
    (dense : Fintype.card V+actual.margin≤4*δ) (ambient : 49≤Fintype.card V)
    (minimum : ∀ v,δ≤degree G.Adj v)
    (connected : ∀ D : Set V,D.ncard<actual.routes → (G.induce Dᶜ).Connected)
    (free : ∀ x y z,G.Adj x y→G.Adj x z→¬G.Adj y z)
    (P : Path G.Adj (p+1)) (start : 3≤p) (bound : p≤31) (last : p≤needed) : Extends P := by
  obtain ⟨e,⟨routes,degree,margin,_⟩,floor,ways⟩ := approved
  exact C35TriangleAdvance.extend G e.mode floor (degree.trans stock) (by omega) ambient minimum
    (fun D few=>connected D (few.trans_le routes)) free P start bound (ways p start last)

theorem advance_seed {V : Type} [Fintype V] {p δ needed : Nat}
    (G : SimpleGraph V) (actual : Mode)
    (approved : Supported actual needed ∨ Low actual) (stock : actual.stock≤δ)
    (dense : Fintype.card V+actual.margin≤4*δ) (ambient : 49≤Fintype.card V)
    (minimum : ∀ v,δ≤degree G.Adj v)
    (connected : ∀ D : Set V,D.ncard<actual.routes → (G.induce Dᶜ).Connected)
    (free : ∀ x y z,G.Adj x y→G.Adj x z→¬G.Adj y z)
    (P : Path G.Adj (p+1)) (start : 3≤p) (bound : p≤31) (last : p≤needed) : Extends P := by
  rcases approved with usual|⟨links,degree,margin⟩
  · exact advance G actual usual stock dense ambient minimum connected free P start bound last
  exact C35TriangleWeak.extend G (degree.trans stock) (by omega) ambient minimum
    (fun D few=>connected D (few.trans_le links)) free P start (by omega)

#print axioms seed
#print axioms bip
#print axioms advance_seed
end Erdos556External.C35TriangleBook
end

-- C35TriangleDeparture
section
namespace Erdos556External.C35TriangleDeparture
open SimpleGraph Erdos556.OddWindows GraphBicycles ActualOddBase ActualCoreComponents PathExtension
open TwoPathExtension (degree)
open C35TriangleNumbers (extra loss triangle bipartite roof)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 5500000

macro "c35TriangleDeletedCount%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `OddGeneralDeletionMargin
    `Erdos556External.OddGeneralDeletionMargin.deleted_count))
macro "c35TriangleFree%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `OddGeneralDeletionMargin
    `Erdos556External.OddGeneralDeletionMargin.no_triangle))

theorem extend {V : Type} [Fintype V] (G : SimpleGraph V) (s : Fin 138)
    (order : Fintype.card V=s.val) (lo : 69≤s.val)
    (minimum : ∀ v,Odd17Ramp.minimumDegree 17 s.val≤degree G.Adj v)
    (connected : ∀ D : Set V,D.ncard<Odd17LateRows.links s.val → (G.induce Dᶜ).Connected)
    {t p : Nat} (T : OddBase G t) (B : Bicycle T p) (nontriangle : 2≤t)
    (before : p+t+1<35) : Extends B.standardDeleted := by
  classical
  let δ := Odd17Ramp.minimumDegree 17 s.val
  let k := Odd17LateRows.links s.val
  let m := triangle s.val t
  let D := T.deleted
  let H := G.induce Dᶜ
  have dCount : D.ncard=2*t-1 := c35TriangleDeletedCount% T
  have few := T.deleted_few
  have size := complement_order D
  have small := T.small
  have pBound : p≤31 := by omega
  have pRoof : p≤roof t := by unfold roof;omega
  have ready : C35TriangleModes.Supported m (roof t) ∨ C35TriangleNumbers.Low m :=
    C35TriangleBook.seed s lo nontriangle (by omega)
  have raw : 25≤δ ∧ s.val+8≤4*δ := C35TriangleNumbers.stock s lo
  have linkRange : 15≤k := (Odd17LateRows.links_range s.val).1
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
    c35TriangleFree% G T (by omega) x y z xy xz
  have extraCap := C35TriangleNumbers.extra_small s.val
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
    exact C35TriangleBook.advance_seed H m ready (by omega) (by omega) (by omega) remains linked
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
  obtain ⟨q,qLo,qHi,R,start,finish⟩ := C35TriangleBook.advance_seed J m ready (by omega)
    (by omega) (by omega) (degreeAfter E rfl) linked
    (fun x y z xy xz=>noTriangle x.val.val y.val.val z.val.val xy xz) Q B.long pBound pRoof
  let U : Path H.Adj (p+q+1) :=
    ⟨fun i=>(R.vertex i).val,fun _ _ same=>R.injective (Subtype.ext same),fun i=>R.step i⟩
  exact ⟨q,qLo,qHi,U,congrArg Subtype.val start,congrArg Subtype.val finish⟩

theorem bipartite_extend {V : Type} [Fintype V] (G : SimpleGraph V) (s : Fin 138)
    (order : Fintype.card V=s.val) (lo : 69≤s.val)
    (minimum : ∀ v,Odd17Ramp.minimumDegree 17 s.val≤degree G.Adj v)
    (connected : ∀ D : Set V,D.ncard<Odd17LateRows.links s.val → (G.induce Dᶜ).Connected)
    (free : ∀ x y z,G.Adj x y → G.Adj x z → ¬G.Adj y z)
    {p : Nat} (P : Path G.Adj (p+1)) (start : 3≤p) (last : p≤31) : Extends P := by
  let δ := Odd17Ramp.minimumDegree 17 s.val
  let m := bipartite s.val
  have raw : 25≤δ ∧ s.val+8≤4*δ := C35TriangleNumbers.stock s lo
  have mStock : m.stock=δ := rfl
  have mMargin : m.margin=4*δ-s.val := rfl
  exact C35TriangleBook.advance G m (C35TriangleBook.bip s lo) (by omega) (by omega) (by omega) minimum
    connected free P start last last

#print axioms extend
#print axioms bipartite_extend
end Erdos556External.C35TriangleDeparture
end

-- C35TriangleInterfaces
section
namespace Erdos556External.C35TriangleInterfaces
open SimpleGraph Erdos556.OddWindows
set_option autoImplicit false

theorem triangle : Odd17CycleMixed.Triangle := by
  intro V _ G s order lo minimum connected t p T B nontriangle before
  exact C35TriangleDeparture.extend G s order lo minimum connected T B nontriangle before

theorem bipartite : Odd17LateDeparture.BipartiteAdvance := by
  intro V _ G lower upper minimum connected part proper p P first last
  let s : Fin 138 := ⟨Fintype.card V,by omega⟩
  have noTriangle (x y z : V) (a : G.Adj x y) (b : G.Adj x z) : ¬G.Adj y z := by
    intro c
    have first := proper _ _ a
    have second := proper _ _ b
    have third := proper _ _ c
    cases ex : part x <;> cases ey : part y <;> cases ez : part z <;> simp_all
  exact C35TriangleDeparture.bipartite_extend G s rfl lower minimum connected noTriangle P first last

#print axioms triangle
#print axioms bipartite
end Erdos556External.C35TriangleInterfaces
end
