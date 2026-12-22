module
import all Erdos556.CommonNeighbourPools
import all Erdos556.IndexedPaths
import all Erdos556.OddReturn

/-! Private #556, Christian Hissibini.
r85 IMPAIRS-QUATRE-RESERVOIRS-CODEGRES-COMMUNS.md, "Une arête de parité".
Uniform real codegrees construct an alternating path with prescribed ends;
an internal edge closes it. This will force the low-green-degree set X to
be a green clique, rather than postulating its clique property.
-/
namespace Erdos556External.UniformAlternating

open Erdos556 Erdos556Splices CommonNeighbourPools DistinctRepresentatives

theorem prescribed_order {V : Type u} (family : List V) (distinct : family.Nodup)
    (g : Nat) (two : 2 ≤ g) (enough : g ≤ family.length)
    (u v : V) (uIn : u ∈ family) (vIn : v ∈ family) (different : u ≠ v) :
    ∃ order : List V,order.Nodup ∧ order.length=g ∧ order ⊆ family ∧
      order.head?=some u ∧ order.getLast?=some v := by
  classical
  let free := available family [u,v]
  let middle := free.take (g-2)
  have budget := available_budget family [u,v] distinct
  have enoughFree : g-2 ≤ free.length := by
    change family.length ≤ free.length+[u,v].length at budget
    simp only [List.length_cons,List.length_nil] at budget
    omega
  have size : middle.length=g-2 := by simp [middle,List.length_take,Nat.min_eq_left enoughFree]
  have middleMember : ∀ x ∈ middle,x ∈ family ∧ x ≠ u ∧ x ≠ v := by
    intro x hx
    have mem := (mem_available x family [u,v]).mp (List.mem_of_mem_take hx)
    exact ⟨mem.1,fun eq => mem.2 (by simp [eq]),fun eq => mem.2 (by simp [eq])⟩
  have freeDistinct : free.Nodup := distinct.filter _
  have middleDistinct : middle.Nodup := freeDistinct.take
  refine ⟨u::(middle++[v]),?_,?_,?_,rfl,?_⟩
  · rw [List.nodup_cons]
    constructor
    · intro member
      rcases List.mem_append.mp member with left | right
      · exact (middleMember u left).2.1 rfl
      · exact different (by simpa using right)
    · rw [List.nodup_append]
      refine ⟨middleDistinct,by simp,?_⟩
      intro x hx y hy equal
      have eq : y=v := by simpa using hy
      exact (middleMember x hx).2.2 (equal.trans eq)
  · simp only [List.length_cons,List.length_append,List.length_nil,size]
    omega
  · intro x hx
    rcases List.mem_cons.mp hx with eq | mem
    · simpa only [eq] using uIn
    · rcases List.mem_append.mp mem with hm | hv
      · exact (middleMember x hm).1
      · have eq : x=v := by simpa using hv
        simpa only [eq] using vIn
  · change ((u::middle)++[v]).getLast?=some v
    exact List.getLast?_concat

theorem close_simple_path {N n : Nat} (colour : EdgeColouring N) (c : Fin 3)
    (positive : 0 < n) (p : OddWindows.Path (fun u v => colour u v=c) n)
    (closing : colour (p.vertex ⟨n-1,by omega⟩) (p.vertex ⟨0,positive⟩)=c) :
    MonochromaticCycle n colour := by
  refine ⟨p.vertex,p.injective,c,?_⟩
  intro i
  by_cases wraps : i.val+1=n
  · have last : i=(⟨n-1,by omega⟩ : Fin n) := by
      apply Fin.ext
      change i.val=n-1
      omega
    have first : next i=(⟨0,positive⟩ : Fin n) := by
      apply Fin.ext
      simp [next,wraps]
    rw [first,last]
    exact closing
  · have hi := i.isLt
    have modulo : (i.val+1)%n=i.val+1 := Nat.mod_eq_of_lt (by omega)
    simpa only [next,modulo] using p.step ⟨i.val,by omega⟩

theorem allocate_chain {N g : Nat} (positive : 0 < g)
    (vertices order : List (Fin N)) (verticesDistinct : vertices.Nodup)
    (orderDistinct : order.Nodup) (size : order.length=g)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x) (c : Fin 3)
    (outside : ∀ u ∈ order,∀ x ∈ vertices,u ≠ x)
    (codegrees : ∀ u ∈ order,∀ v ∈ order,u ≠ v →
      g-1 ≤ (common vertices colour c u v).length) :
    ∃ chain : OddReturn.ReservedChain (fun u v => colour u v=c) g,
      (∀ i,chain.witness i=order[i.val]'(by omega)) ∧
      ∀ i,chain.anchor i ∈ vertices := by
  classical
  let witness : Fin g → Fin N := fun i => order[i.val]'(by omega)
  have witnessDistinct : Function.Injective witness := by
    intro i j eq
    exact Fin.ext (orderDistinct.eq_of_getElem_eq (by omega) (by omega) eq)
  let choices := fun i : Fin (g-1) => common vertices colour c
    (witness ⟨i.val,by omega⟩) (witness ⟨i.val+1,by omega⟩)
  have enough : ∀ i,g-1 ≤ (choices i).length := by
    intro i
    apply codegrees _ (List.getElem_mem _) _ (List.getElem_mem _)
    intro eq
    have same := congrArg Fin.val (witnessDistinct eq)
    simp at same
  obtain ⟨anchor,anchorDistinct,member⟩ := select (g-1) choices
    (fun _ => common_distinct _ _ _ _ _ verticesDistinct) enough
  refine ⟨{
    witness := witness
    anchor := anchor
    witnessesDistinct := witnessDistinct
    anchorsDistinct := anchorDistinct
    disjoint := by
      intro i j
      exact outside _ (List.getElem_mem _) _ ((mem_common _ _ _ _ _ _).mp (member j)).1
    enter := fun i => (common_transition _ _ symmetric _ _ _ _ (member i)).1
    leave := fun i => (common_transition _ _ symmetric _ _ _ _ (member i)).2
  },fun _ => rfl,fun i => ((mem_common _ _ _ _ _ _).mp (member i)).1⟩

theorem cycle_from_internal_edge {N m : Nat} (positive : 0 < m)
    (vertices family : List (Fin N)) (verticesDistinct : vertices.Nodup)
    (familyDistinct : family.Nodup) (enough : m+1 ≤ family.length)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x) (c : Fin 3)
    (outside : ∀ u ∈ family,∀ x ∈ vertices,u ≠ x)
    (codegrees : ∀ u ∈ family,∀ v ∈ family,u ≠ v →
      m ≤ (common vertices colour c u v).length)
    (u v : Fin N) (uIn : u ∈ family) (vIn : v ∈ family)
    (different : u ≠ v) (edge : colour u v=c) :
    MonochromaticCycle (2*m+1) colour := by
  obtain ⟨order,distinct,size,subset,first,last⟩ := prescribed_order family familyDistinct
    (m+1) (by omega) enough u v uIn vIn different
  obtain ⟨chain,witnessEq,anchorsIn⟩ := allocate_chain (by omega : 0 < m+1)
    vertices order verticesDistinct distinct size colour symmetric c
    (fun w hw x hx => outside w (subset hw) x hx)
    (by intro a ha b hb diff; simpa using codegrees a (subset ha) b (subset hb) diff)
  have chainFirst : chain.witness ⟨0,by omega⟩=u := by
    rw [witnessEq]
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega)] at first
    exact Option.some.inj first
  have chainLast : chain.witness ⟨m,by omega⟩=v := by
    rw [witnessEq]
    rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega)] at last
    simpa only [size,Nat.add_sub_cancel] using Option.some.inj last
  have cycleSize : 2*(m+1)-1=2*m+1 := by omega
  rw [← cycleSize]
  apply close_simple_path colour c (by omega) chain.path
  have tail : 2*(m+1)-1-1=2*(m+1)-2 := by omega
  simp only [tail]
  rw [chain.last (by omega),chain.first (by omega)]
  have lastIndex : m+1-1=m := by omega
  simp only [lastIndex,chainLast,chainFirst]
  exact (symmetric v u).trans edge

#check prescribed_order
#print axioms prescribed_order
#check close_simple_path
#print axioms close_simple_path
#check allocate_chain
#print axioms allocate_chain
#check cycle_from_internal_edge
#print axioms cycle_from_internal_edge

end Erdos556External.UniformAlternating
