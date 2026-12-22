module
public meta import Lean.PrivateName
import all C35TriangleRoutes
import all C33Basis
import all OddSafeTriangleDeletionWithRoom
import all Erdos556External.OddAdaptivePathAdvance

-- C33TriangleModes
section
namespace Erdos556External.C33TriangleModes
open Odd22TriangleAdvance (Mode)
open C35TriangleAdvance (check)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

structure Table where
  mode : Mode
  roof : Nat

def pathChecks (entry : Table) : Bool :=
  (List.range (entry.roof-2)).all fun p=>check entry.mode (p+3)

theorem at_path (entry : Table) (checks : pathChecks entry=true) {p : Nat} (lo : 3≤p)
    (hi : p≤entry.roof) : check entry.mode p=true := by
  have result := List.all_eq_true.mp checks (p-3) (List.mem_range.mpr (by omega))
  simpa only [show p-3+3=p by omega] using result

def catalogue : List Table :=
  [⟨⟨13,27,10⟩,28⟩, ⟨⟨14,27,9⟩,29⟩, ⟨⟨15,25,31⟩,29⟩, ⟨⟨16,24,30⟩,29⟩, ⟨⟨16,26,28⟩,29⟩, ⟨⟨17,25,27⟩,29⟩, ⟨⟨17,28,8⟩,28⟩, ⟨⟨18,24,9⟩,29⟩, ⟨⟨18,25,8⟩,29⟩, ⟨⟨18,28,7⟩,29⟩, ⟨⟨19,28,6⟩,29⟩, ⟨⟨20,29,5⟩,29⟩]

def Fits (actual : Mode) (needed : Nat) (candidate : Table) : Prop :=
  candidate.mode.routes≤actual.routes ∧ candidate.mode.stock≤actual.stock ∧
    candidate.mode.margin≤actual.margin ∧ needed≤candidate.roof

instance (actual : Mode) (needed : Nat) (candidate : Table) :
    Decidable (Fits actual needed candidate) := by
  unfold Fits
  infer_instance

def possible (actual : Mode) (needed : Nat) : Bool :=
  catalogue.any fun e=>decide (Fits actual needed e)

private theorem every (i : Fin 12) :
    let entry := catalogue.get ⟨i.val,by change i.val<12;exact i.isLt⟩
    (pathChecks entry && decide (23≤entry.mode.stock))=true := by
  fin_cases i <;> decide +kernel

def Supported (actual : Mode) (needed : Nat) : Prop :=
  ∃ e, Fits actual needed e ∧ 23≤e.mode.stock ∧ ∀ p : Nat, 3≤p → p≤needed → check e.mode p=true

theorem supported (actual : Mode) (needed : Nat) (found : possible actual needed=true) :
    Supported actual needed := by
  obtain ⟨m,listed,fit⟩ := List.any_eq_true.mp found
  obtain ⟨j,same⟩ := List.mem_iff_get.mp listed
  let i : Fin 12 := ⟨j.val,by have h:=j.isLt; change j.val<12 at h;exact h⟩
  have proof := every i
  change (pathChecks (catalogue.get j) && decide (23≤(catalogue.get j).mode.stock))=true at proof
  rw [same] at proof
  have fits : Fits actual needed m := of_decide_eq_true fit
  obtain ⟨coverage,floor⟩ := Bool.and_eq_true_iff.mp proof
  exact ⟨m,fits,of_decide_eq_true floor,fun p lo hi=>at_path m coverage lo (hi.trans fits.2.2.2)⟩

#print axioms supported
end Erdos556External.C33TriangleModes
end

-- C33TriangleNumbers
section
namespace Erdos556External.C33TriangleNumbers
open Odd22TriangleAdvance
set_option autoImplicit false
set_option maxRecDepth 32768

def extra (s : Nat) : Nat :=
  if [103, 107, 111, 115, 124, 128].contains s then 1 else 0

theorem extra_small (s : Nat) : extra s≤1 := by
  unfold extra
  split_ifs <;> omega

def loss (s t : Nat) : Nat := 2*t-1+(if t=2 then extra s else 0)

def triangle (s t : Nat) : Mode :=
  let d := Odd16Ramp.minimumDegree 16 s
  let lost := loss s t
  ⟨Odd16LateRows.links s-lost,d-2,4*d-s+lost-8⟩

def bipartite (s : Nat) : Mode :=
  let d := Odd16Ramp.minimumDegree 16 s
  ⟨Odd16LateRows.links s,d,4*d-s⟩

def roof (t : Nat) : Nat := 31-t

def Low (mode : Mode) : Prop :=
  21≤mode.routes ∧ 30≤mode.stock ∧ 4≤mode.margin

instance (mode : Mode) : Decidable (Low mode) := by unfold Low;infer_instance

theorem stock (s : Fin 130) (lo : 65≤s.val) :
    24≤Odd16Ramp.minimumDegree 16 s.val ∧ s.val+8≤4*(Odd16Ramp.minimumDegree 16 s.val) := by
  have all : ∀ s : Fin 130,65≤s.val →
      24≤Odd16Ramp.minimumDegree 16 s.val ∧ s.val+8≤4*(Odd16Ramp.minimumDegree 16 s.val) := by
    decide +kernel
  exact all s lo

#print axioms stock
end Erdos556External.C33TriangleNumbers
end

-- C33TriangleBook
section
namespace Erdos556External.C33TriangleBook
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open Odd22TriangleAdvance (Mode)
open C33TriangleNumbers C33TriangleModes
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def tests (s : Nat) : Bool :=
  (decide (s<102) || ((possible (triangle s 2) 29 || decide (Low (triangle s 2))) &&
    possible (triangle s 3) 28)) && possible (bipartite s) 29

private theorem all_orders (s : Fin 130) (lo : 65≤s.val) : tests s.val=true := by
  have tables : ∀ j : Fin 130,65≤j.val → tests j.val=true := by decide +kernel
  exact tables s lo

theorem seed (s : Fin 130) (lo : 102≤s.val) {t : Nat} (tLo : 2≤t) (tHi : t≤3) :
    Supported (triangle s.val t) (roof t) ∨ Low (triangle s.val t) := by
  obtain ⟨test,_⟩ := Bool.and_eq_true_iff.mp (all_orders s (by omega))
  have both := (Bool.or_eq_true_iff.mp test).resolve_left (fun bad=>Nat.not_lt.mpr lo (of_decide_eq_true bad))
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp both
  rcases (show t=2 ∨ t=3 by omega) with rfl|rfl
  · exact (Bool.or_eq_true_iff.mp a).elim (fun old=>Or.inl (supported _ 29 old))
      (fun new=>Or.inr (of_decide_eq_true new))
  exact Or.inl (supported _ 28 b)

theorem bip (s : Fin 130) (lo : 65≤s.val) : Supported (bipartite s.val) 29 :=
  supported _ 29 (Bool.and_eq_true_iff.mp (all_orders s lo)).2

theorem advance {V : Type} [Fintype V] {p δ needed : Nat} (G : SimpleGraph V) (actual : Mode)
    (approved : Supported actual needed) (stock : actual.stock≤δ)
    (dense : Fintype.card V+actual.margin≤4*δ) (ambient : 49≤Fintype.card V)
    (minimum : ∀ v,δ≤degree G.Adj v)
    (connected : ∀ D : Set V,D.ncard<actual.routes → (G.induce Dᶜ).Connected)
    (free : ∀ x y z,G.Adj x y→G.Adj x z→¬G.Adj y z)
    (P : Path G.Adj (p+1)) (start : 3≤p) (bound : p≤29) (last : p≤needed) : Extends P := by
  obtain ⟨e,⟨routes,degree,margin,_⟩,floor,ways⟩ := approved
  exact C35TriangleAdvance.extend G e.mode floor (degree.trans stock) (by omega) ambient minimum
    (fun D few=>connected D (few.trans_le routes)) free P start (by omega) (ways p start last)

theorem advance_seed {V : Type} [Fintype V] {p δ needed : Nat}
    (G : SimpleGraph V) (actual : Mode)
    (approved : Supported actual needed ∨ Low actual) (stock : actual.stock≤δ)
    (dense : Fintype.card V+actual.margin≤4*δ) (ambient : 49≤Fintype.card V)
    (minimum : ∀ v,δ≤degree G.Adj v)
    (connected : ∀ D : Set V,D.ncard<actual.routes → (G.induce Dᶜ).Connected)
    (free : ∀ x y z,G.Adj x y→G.Adj x z→¬G.Adj y z)
    (P : Path G.Adj (p+1)) (start : 3≤p) (bound : p≤29) (last : p≤needed) : Extends P := by
  rcases approved with usual|⟨links,degree,margin⟩
  · exact advance G actual usual stock dense ambient minimum connected free P start bound last
  exact C35TriangleWeak.extend G (degree.trans stock) (by omega) ambient minimum
    (fun D few=>connected D (few.trans_le links)) free P start (by omega)

#print axioms seed
#print axioms bip
#print axioms advance_seed
end Erdos556External.C33TriangleBook
end

-- C33TriangleDeparture
section
namespace Erdos556External.C33TriangleDeparture
open SimpleGraph Erdos556.OddWindows GraphBicycles ActualOddBase ActualCoreComponents PathExtension
open TwoPathExtension (degree)
open C33TriangleNumbers (extra loss triangle bipartite roof)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 5500000

macro "c33TriangleDeletedCount%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `OddGeneralDeletionMargin
    `Erdos556External.OddGeneralDeletionMargin.deleted_count))
macro "c33TriangleFree%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `OddGeneralDeletionMargin
    `Erdos556External.OddGeneralDeletionMargin.no_triangle))

theorem extend {V : Type} [Fintype V] (G : SimpleGraph V) (s : Fin 130)
    (order : Fintype.card V=s.val) (lo : 65≤s.val)
    (minimum : ∀ v,Odd16Ramp.minimumDegree 16 s.val≤degree G.Adj v)
    (connected : ∀ D : Set V,D.ncard<Odd16LateRows.links s.val → (G.induce Dᶜ).Connected)
    {t p : Nat} (T : OddBase G t) (B : Bicycle T p) (nontriangle : 2≤t) (late : 102≤s.val)
    (before : p+t+1<33) : Extends B.standardDeleted := by
  classical
  let δ := Odd16Ramp.minimumDegree 16 s.val
  let k := Odd16LateRows.links s.val
  let m := triangle s.val t
  let D := T.deleted
  let H := G.induce Dᶜ
  have dCount : D.ncard=2*t-1 := c33TriangleDeletedCount% T
  have few := T.deleted_few
  have size := complement_order D
  have small := T.small
  have pBound : p≤29 := by omega
  have pRoof : p≤roof t := by unfold roof;omega
  have ready : C33TriangleModes.Supported m (roof t) ∨ C33TriangleNumbers.Low m :=
    C33TriangleBook.seed s late nontriangle (by omega)
  have raw : 24≤δ ∧ s.val+8≤4*δ := C33TriangleNumbers.stock s lo
  have linkRange : 15≤k := (Odd16LateRows.links_range s.val).1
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
    c33TriangleFree% G T (by omega) x y z xy xz
  have extraCap := C33TriangleNumbers.extra_small s.val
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
    exact C33TriangleBook.advance_seed H m ready (by omega) (by omega) (by omega) remains linked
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
  obtain ⟨q,qLo,qHi,R,start,finish⟩ := C33TriangleBook.advance_seed J m ready (by omega)
    (by omega) (by omega) (degreeAfter E rfl) linked
    (fun x y z xy xz=>noTriangle x.val.val y.val.val z.val.val xy xz) Q B.long pBound pRoof
  let U : Path H.Adj (p+q+1) :=
    ⟨fun i=>(R.vertex i).val,fun _ _ same=>R.injective (Subtype.ext same),fun i=>R.step i⟩
  exact ⟨q,qLo,qHi,U,congrArg Subtype.val start,congrArg Subtype.val finish⟩

theorem bipartite_extend {V : Type} [Fintype V] (G : SimpleGraph V) (s : Fin 130)
    (order : Fintype.card V=s.val) (lo : 65≤s.val)
    (minimum : ∀ v,Odd16Ramp.minimumDegree 16 s.val≤degree G.Adj v)
    (connected : ∀ D : Set V,D.ncard<Odd16LateRows.links s.val → (G.induce Dᶜ).Connected)
    (free : ∀ x y z,G.Adj x y → G.Adj x z → ¬G.Adj y z)
    {p : Nat} (P : Path G.Adj (p+1)) (start : 3≤p) (last : p≤29) : Extends P := by
  let δ := Odd16Ramp.minimumDegree 16 s.val
  let m := bipartite s.val
  have raw : 24≤δ ∧ s.val+8≤4*δ := C33TriangleNumbers.stock s lo
  have mStock : m.stock=δ := rfl
  have mMargin : m.margin=4*δ-s.val := rfl
  exact C33TriangleBook.advance G m (C33TriangleBook.bip s lo) (by omega) (by omega) (by omega) minimum
    connected free P start last last

#print axioms extend
#print axioms bipartite_extend
end Erdos556External.C33TriangleDeparture
end

-- C33TriangleInterfaces
section
namespace Erdos556External.C33TriangleInterfaces
open SimpleGraph Erdos556.OddWindows
set_option autoImplicit false

theorem triangle : Odd16CycleMixed.Triangle := by
  intro V _ G s order lo minimum connected t p T B nontriangle late before
  exact C33TriangleDeparture.extend G s order lo minimum connected T B nontriangle late before

theorem bipartite : Odd16LateDeparture.BipartiteAdvance := by
  intro V _ G lower upper minimum connected part proper p P first last
  let s : Fin 130 := ⟨Fintype.card V,by omega⟩
  have noTriangle (x y z : V) (a : G.Adj x y) (b : G.Adj x z) : ¬G.Adj y z := by
    intro c
    have first := proper _ _ a
    have second := proper _ _ b
    have third := proper _ _ c
    cases ex : part x <;> cases ey : part y <;> cases ez : part z <;> simp_all
  exact C33TriangleDeparture.bipartite_extend G s rfl lower minimum connected noTriangle P first last

#print axioms triangle
#print axioms bipartite
end Erdos556External.C33TriangleInterfaces
end
