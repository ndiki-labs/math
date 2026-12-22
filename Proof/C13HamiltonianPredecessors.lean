module
public meta import Lean.PrivateName
import all C12HFSPredecessor
import all C13HamiltonianOneOutside
import all C13HamiltonianOutsidePair

/-! Christian Hissibini, private. Bring the actual single or double
omission back to the physical graph of the Hamiltonian hypothesis. -/
namespace Erdos556External.C13HamiltonianPredecessors

open RamseyC12 C12RostaFrame C12ShortCircumference
open RamseyC9 (cycleStep)
open ExteriorBlockReduction
set_option autoImplicit false

macro "c9HamiltonFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `RamseyC9.BrandtNine name.getId))

structure Two {n : Nat} (G : Graph n) where
  retained : Rim G (n-2)
  first : Fin n
  second : Fin n
  different : first≠second
  edge : (relation G).Adj first second
  freshFirst : first∉Set.range retained.vertices
  freshSecond : second∉Set.range retained.vertices
  lower : n-3≤(relation G).degreeIn (List.finRange n) first+
    (relation G).degreeIn (List.finRange n) second

theorem one {n : Nat} (G : Graph n) (room : 2≤n) (R : Rim G (n-1)) :
    ∃ a : Fin n,∀ x,x∈Set.range R.vertices↔x≠a := by
  classical
  obtain ⟨L,nd,away,covers,perm,size⟩ := RamseyC9.Graph.partition_around R.vertices R.vertices.injective
  have len : L.length=1 := by omega
  cases L with
  | nil => simp at len
  | cons a tail =>
    have empty : tail=[] := List.length_eq_zero_iff.mp (by
      change tail.length+1=1 at len
      omega)
    subst tail
    refine ⟨a,fun x=>⟨?_,?_⟩⟩
    · rintro ⟨i,rfl⟩
      exact (away a (List.mem_singleton.mpr rfl) i).symm
    intro ne
    by_contra no
    have hit := covers x (fun i eq=>no ⟨i,eq.symm⟩)
    exact ne (List.mem_singleton.mp hit)

theorem two {n : Nat} (G : Graph n) (room : 15≤n)
    (hamiltonian : G.ContainsCycle n) (absent : ¬G.ContainsCycle (n-1))
    (dense : (n-1)*(n-1)+4<4*G.edgeCount) : Nonempty (Two G) := by
  let H := relation G
  obtain ⟨f,inj,cycle⟩ := (C12RimSplice.exact_iff G).mpr hamiltonian
  let K := H.induced f
  have rim (i : Fin n) : K.Adj i (cycleStep i 1) := cycle i
  have no : ¬ContainsExact K (n-1) := by
    rintro ⟨g,once,links⟩
    exact absent ((C12RimSplice.exact_iff G).mp ⟨f∘g,inj.comp once,links⟩)
  have edges : K.edgeCount=G.edgeCount := by
    rw [(c9HamiltonFact% RamseyC9.Graph.edgeCount_of_spanning_labels) H f inj,edge_count G]
  have gap : n*(n-2)+1=(n-1)*(n-1) := by
    obtain ⟨q,h⟩ := Nat.exists_eq_add_of_le (show 2≤n by omega)
    rw [h]
    rw [show 2+q-1=q+1 by omega]
    simp only [Nat.add_sub_cancel_left]
    ring
  obtain ⟨P⟩ := HFSPredecessorPair.recruit K (by omega) rim no (by omega)
  let R : Rim G (n-2) := ⟨⟨f∘P.cycle,inj.comp P.injective⟩,by
    intro i j next
    have equal : j=Erdos556.next i := Fin.ext next
    subst j
    exact P.rim i⟩
  have firstFresh : f P.a∉Set.range R.vertices :=
    fun ⟨i,eq⟩=>P.outsideA i (inj eq.symm)
  have secondFresh : f P.b∉Set.range R.vertices :=
    fun ⟨i,eq⟩=>P.outsideB i (inj eq.symm)
  have degree (i : Fin n) : K.degreeIn (List.finRange n) i=H.degreeIn (List.finRange n) (f i) :=
    (c9HamiltonFact% RamseyC9.Graph.degreeIn_spanning_labels) H f inj i
  have lower := P.degrees
  rw [degree,degree] at lower
  exact ⟨⟨R,f P.a,f P.b,fun eq=>P.different (inj eq),P.adjacent,firstFresh,secondFresh,lower⟩⟩

#print axioms one
#print axioms two
end Erdos556External.C13HamiltonianPredecessors
