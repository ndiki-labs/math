module
import all Splices
import all Erdos556.OddWindows
import all Erdos556.PivotOpening

/-! Private #556 formalization, Christian Hissibini.
Connect the list-based pivot construction to the indexed, injective order
required by ReservedChain / ReturnFor, retaining the same witness family W.
-/
namespace Erdos556.IndexedPaths

open Erdos556Splices
open OddWindows (Path)

theorem chain_step {V : Type u} {edge : V → V → Prop} {vertices : List V}
    (chain : Chain edge vertices) (i : Nat) (hi : i+1 < vertices.length) :
    edge vertices[i] vertices[i+1] := by
  induction chain generalizing i with
  | nil => simp at hi
  | single x => simp at hi
  | @cons x y tail xy chain ih =>
    cases i with
    | zero => exact xy
    | succ i =>
      have h : i+1 < (y::tail).length := by simpa using hi
      simpa using ih i h

def ofList {V : Type u} {edge : V → V → Prop} {g : Nat}
    (vertices : List V) (simple : Simple edge vertices) (size : vertices.length = g) :
    Path edge g where
  vertex i := vertices[i.val]'(by rw [size]; exact i.isLt)
  injective := by
    intro i j equal
    apply Fin.ext
    exact simple.1.eq_of_getElem_eq (by omega) (by omega) equal
  step := by
    intro i
    exact chain_step simple.2 i.val (by rw [size]; omega)

theorem ofList_first {V : Type u} {edge : V → V → Prop} {g : Nat}
    (vertices : List V) (simple : Simple edge vertices) (size : vertices.length = g)
    (positive : 0 < g) (u : V) (first : vertices.head? = some u) :
    (ofList vertices simple size).vertex ⟨0, positive⟩ = u := by
  have h : 0 < vertices.length := by omega
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h] at first
  exact Option.some.inj first

theorem ofList_last {V : Type u} {edge : V → V → Prop} {g : Nat}
    (vertices : List V) (simple : Simple edge vertices) (size : vertices.length = g)
    (positive : 0 < g) (v : V) (last : vertices.getLast? = some v) :
    (ofList vertices simple size).vertex ⟨g-1, by omega⟩ = v := by
  have h : vertices.length-1 < vertices.length := by omega
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem h] at last
  have equal := Option.some.inj last
  simpa only [ofList, size] using equal

theorem ofList_inFamily {V : Type u} {edge : V → V → Prop} {g : Nat}
    (vertices : List V) (simple : Simple edge vertices) (size : vertices.length = g)
    (W : Fin g → V) (same : vertices.Perm (List.ofFn W)) :
    ∀ i, ∃ j, (ofList vertices simple size).vertex i = W j := by
  intro i
  have mem : (ofList vertices simple size).vertex i ∈ vertices := List.getElem_mem _
  obtain ⟨j, hj⟩ := List.mem_ofFn.mp (same.mem_iff.mp mem)
  exact ⟨j, hj.symm⟩

/-- The pivot opening now returns an indexed injective order in exactly the
original family W, with the prescribed first and last witnesses.
The cut-path decomposition and the three new transitions remain explicit.
-/
theorem openPivotToIndexedOrder {V : Type u} {edge : V → V → Prop} {g : Nat}
    (symmetric : ∀ {x y}, edge x y → edge y x)
    (W : Fin g → V) (positive : 0 < g)
    (pre post other : List V) (u v p q b a z : V)
    (originalDistinct : (pre ++ [z] ++ post ++ other).Nodup)
    (originalFamily : (pre ++ [z] ++ post ++ other).Perm (List.ofFn W))
    (preOk : Simple edge pre) (postOk : Simple edge post) (otherOk : Simple edge other)
    (start : pre.head? = some u) (preEnd : pre.getLast? = some p)
    (postStart : post.head? = some q) (postEnd : post.getLast? = some b)
    (otherStart : other.head? = some v) (otherEnd : other.getLast? = some a)
    (replaceOld : edge p q) (intoPivot : edge b z) (fromPivot : edge z a) :
    ∃ order : Path edge g,
      order.vertex ⟨0, positive⟩ = u ∧
      order.vertex ⟨g-1, by omega⟩ = v ∧
      (∀ i, ∃ j, order.vertex i = W j) := by
  obtain ⟨simple, first, last, perm, _⟩ :=
    PivotOpening.openAtInteriorPivot symmetric pre post other u v p q b a z
      originalDistinct preOk postOk otherOk start preEnd postStart postEnd
      otherStart otherEnd replaceOld intoPivot fromPivot
  let vertices := pre ++ post ++ [z] ++ other.reverse
  have family : vertices.Perm (List.ofFn W) := perm.trans originalFamily
  have size : vertices.length = g := by simpa using family.length_eq
  exact ⟨ofList vertices simple size, ofList_first _ _ _ positive u first,
    ofList_last _ _ _ positive v last, ofList_inFamily _ _ _ W family⟩

end Erdos556.IndexedPaths
