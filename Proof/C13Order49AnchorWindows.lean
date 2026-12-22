module
import all C13LateTerminalPath
import all C13PathsOnDisjointSets

/-! Christian Hissibini, private. Realize the conflicts used by the
order-49 fixed windows on the actual remainder path. -/
namespace Erdos556External.C13Order49AnchorWindows

open RamseyC12 C12RostaFrame C13ShortestOddRim
open Erdos556.OddWindows (Path)
open C12ShortCircumference (relation)
open C13PathsOnDisjointSets (On connect closes)

set_option autoImplicit false
set_option maxRecDepth 16384

noncomputable def contacts {n t : Nat} (G : Graph n) (A : Fin t ↪ Fin n) (z : Fin n) : Finset (Fin t) :=
  open Classical in Finset.univ.filter (fun a=>(relation G).Adj z (A a))

theorem contact_iff {n t : Nat} (G : Graph n) (A : Fin t ↪ Fin n) (z : Fin n) (a : Fin t) :
    a∈contacts G A z ↔ (relation G).Adj z (A a) := by
  classical
  simp [contacts]

private def lift_core {n t l : Nat} (G : Graph n) (K : RamseyC9.Graph t) (A : Fin t ↪ Fin n)
    (embed : ∀ {a b},K.Adj a b→(relation G).Adj (A a) (A b))
    {a b : Fin t} (P : K.SimplePath l a b) :
    On (relation G) l (A a) (A b) (Set.range A) :=
  ⟨⟨A ∘ P.vertex,A.injective.comp P.injective,
      congrArg A P.first,congrArg A P.last,fun j=>embed (P.consecutive j)⟩,fun j=>⟨P.vertex j,rfl⟩⟩

theorem independent {n t m : Nat} (G : Graph n) (K : RamseyC9.Graph t)
    (A : Fin t ↪ Fin n) (F : Fin m ↪ Fin n)
    (separate : Disjoint (Set.range A) (Set.range F))
    (embed : ∀ {a b},K.Adj a b→(relation G).Adj (A a) (A b))
    (short : MissingShorterOdd G 5)
    (x : Fin m) {a b : Fin t} (ha : a∈contacts G A (F x)) (hb : b∈contacts G A (F x)) :
    ¬K.Adj a b := by
  intro h
  let anchor (y : Fin t) : On (relation G) 0 (A y) (A y) (Set.range A) :=
    ⟨⟨fun _=>A y,fun i j _=>(Fin.eq_zero i).trans (Fin.eq_zero j).symm,rfl,rfl,fun i=>Fin.elim0 i⟩,
     fun _=>⟨y,rfl⟩⟩
  have ne : A a≠A b := fun eq=>by
    have edge := embed h
    rw [eq] at edge
    exact Bool.false_ne_true ((G.loopless _).symm.trans edge)
  let initial := (anchor a).path.snoc (A b) (fun _ equal=>ne equal) (embed h)
  let rim : On (relation G) 1 (A a) (A b) (Set.range A) :=
    ⟨initial,fun i=>by
      induction i using Fin.lastCases with
      | last => rw [initial.last]; exact ⟨b,rfl⟩
      | cast i =>
        have eq : initial.vertex i.castSucc=A a := by simp [initial,anchor,RamseyC9.Graph.SimplePath.snoc]
        rw [eq]
        exact ⟨a,rfl⟩⟩
  let single : On (relation G) 0 (F x) (F x) (Set.range F) :=
    ⟨⟨fun _=>F x,fun i j _=>(Fin.eq_zero i).trans (Fin.eq_zero j).symm,rfl,rfl,fun i=>Fin.elim0 i⟩,
     fun _=>⟨x,rfl⟩⟩
  let joined := connect rim single separate ((relation G).symmetric ((contact_iff G A _ _).mp hb))
  have cycle : G.ContainsCycle 3 := closes G joined ((contact_iff G A _ _).mp ha)
  exact short 3 (by decide) (by decide) cycle

theorem conflict {n t m q l : Nat} (G : Graph n) (K : RamseyC9.Graph t)
    (A : Fin t ↪ Fin n) (F : Fin m ↪ Fin n)
    (separate : Disjoint (Set.range A) (Set.range F))
    (embed : ∀ {a b},K.Adj a b→(relation G).Adj (A a) (A b))
    (walk : Path (relation (G.induced F F.injective)).Adj q)
    (i d : Nat) (fit : i+d<q) (length : l+d+2=13) (avoid : ¬G.ContainsCycle 13)
    {a b : Fin t} (ha : a∈contacts G A (F (walk.vertex ⟨i,by omega⟩)))
    (hb : b∈contacts G A (F (walk.vertex ⟨i+d,fit⟩))) :
    ¬Nonempty (K.SimplePath l a b) := by
  rintro ⟨core⟩
  obtain ⟨tail⟩ := C13LateTerminalPath.interval walk i d fit
  let C := lift_core G K A @embed core
  let W : On (relation G) d (F (walk.vertex ⟨i+d,fit⟩)) (F (walk.vertex ⟨i,by omega⟩)) (Set.range F) :=
    ⟨RamseyC9.Graph.SimplePath.liftInduced F F.injective tail.reverse,
     fun j=>⟨tail.reverse.vertex j,rfl⟩⟩
  let joined := connect C W separate ((relation G).symmetric ((contact_iff G A _ _).mp hb))
  have cycle := closes G joined ((contact_iff G A _ _).mp ha)
  have exactLength : l+1+d+1=13 := by omega
  exact avoid (exactLength ▸ cycle)

theorem no_common_at_one {n t m q : Nat} (G : Graph n)
    (A : Fin t ↪ Fin n) (F : Fin m ↪ Fin n)
    (separate : Disjoint (Set.range A) (Set.range F))
    (walk : Path (relation (G.induced F F.injective)).Adj q)
    (i : Nat) (fit : i+1<q) (short : MissingShorterOdd G 5) (a : Fin t) :
    ¬(a∈contacts G A (F (walk.vertex ⟨i,by omega⟩)) ∧
      a∈contacts G A (F (walk.vertex ⟨i+1,fit⟩))) := by
  rintro ⟨ha,hb⟩
  obtain ⟨edge⟩ := C13LateTerminalPath.interval walk i 1 fit
  let W : On (relation G) 1 (F (walk.vertex ⟨i,by omega⟩)) (F (walk.vertex ⟨i+1,fit⟩)) (Set.range F) :=
    ⟨RamseyC9.Graph.SimplePath.liftInduced F F.injective edge,fun j=>⟨edge.vertex j,rfl⟩⟩
  let C : On (relation G) 0 (A a) (A a) (Set.range A) :=
    ⟨⟨fun _=>A a,fun i j _=>(Fin.eq_zero i).trans (Fin.eq_zero j).symm,rfl,rfl,fun i=>Fin.elim0 i⟩,
     fun _=>⟨a,rfl⟩⟩
  let joined := connect C W separate ((relation G).symmetric ((contact_iff G A _ _).mp ha))
  exact short 3 (by decide) (by decide) (closes G joined ((contact_iff G A _ _).mp hb))

#print axioms independent
#print axioms conflict
#print axioms no_common_at_one
end Erdos556External.C13Order49AnchorWindows
