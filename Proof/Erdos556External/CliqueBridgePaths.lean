module
import all Erdos556External.BridgeOrders
import all Erdos556.IndexedPaths
import all Erdos556.DistinctRepresentatives

/-! Private #556, Christian Hissibini. Necessary common step for the
used odd version of Nikiforov-Schelp Theorem2, section4.1 (arXiv
math/0602627v2): prescribe two ends, possibly inside the nucleus clique,
then build the connecting path using fresh clique interiors. This is
not a standalone progress unit or a supplied stability theorem. -/
namespace Erdos556External.CliqueBridgePaths
open Erdos556 Erdos556Splices DistinctRepresentatives
set_option autoImplicit false

theorem between_ends {N n : Nat} (colour : EdgeColouring N)
    (symmetric : ∀ x y,colour x y=colour y x) (c : Fin 3)
    (clique : List (Fin N)) (distinct : clique.Nodup) (three : 3≤n) (many : n≤clique.length)
    (complete : ∀ x∈clique,∀ y∈clique,x≠y → colour x y=c)
    (u v : Fin N) (different : u≠v)
    (fromU : ∀ x∈clique,u≠x → colour u x=c)
    (fromV : ∀ x∈clique,v≠x → colour v x=c) :
    ∃ p : OddWindows.Path (fun x y => colour x y=c) n,
      p.vertex ⟨0,by omega⟩=u ∧ p.vertex ⟨n-1,by omega⟩=v ∧
      ∀ i,p.vertex i=u ∨ p.vertex i=v ∨ p.vertex i∈clique := by
  classical
  let free := available clique [u,v]
  have budget := available_budget clique [u,v] distinct
  have room : n-2≤free.length := by change clique.length≤free.length+2 at budget;omega
  let middle := free.take (n-2)
  have size : middle.length=n-2 := by simp [middle];omega
  have midND : middle.Nodup := (List.take_sublist _ _).nodup (distinct.filter _)
  have midData : ∀ x∈middle,x∈clique ∧ x≠u ∧ x≠v := by
    intro x hx
    obtain ⟨inside,away⟩ := (mem_available x clique [u,v]).mp (List.mem_of_mem_take hx)
    exact ⟨inside,by simpa using away⟩
  have midNE : middle≠[] := by intro empty;simp only [empty,List.length_nil] at size;omega
  let a := middle.head midNE
  let b := middle.getLast midNE
  have aMem : a∈middle := List.head_mem midNE
  have bMem : b∈middle := List.getLast_mem midNE
  have midChain : Chain (fun x y => colour x y=c) middle :=
    BridgeOrders.complete_chain clique middle _ midND (fun x hx => (midData x hx).1) complete
  have leftSimple := joinSimple (show Simple (fun x y => colour x y=c) [u] from ⟨by simp,.single u⟩)
    ⟨midND,midChain⟩ rfl (List.head?_eq_some_head midNE)
    (fromU a (midData a aMem).1 (Ne.symm (midData a aMem).2.1)) (by
      intro x hx y hy
      have equal : x=u := by simpa using hx
      rw [equal]
      exact Ne.symm (midData y hy).2.1)
  have beforeLast : ([u]++middle).getLast?=some b := by
    simp only [List.getLast?_append,List.getLast?_eq_some_getLast midNE,Option.some_or]
    rfl
  have rightFresh : Disjoint ([u]++middle) [v] := by
    intro x hx y hy
    have equal : y=v := by simpa using hy
    subst y
    rcases List.mem_append.mp hx with atU|mid
    · have same : x=u := by simpa using atU
      simpa only [same] using different
    · exact (midData x mid).2.2
  have fullSimple := joinSimple leftSimple
    (show Simple (fun x y => colour x y=c) [v] from ⟨by simp,.single v⟩)
    beforeLast rfl ((symmetric _ _).trans (fromV b (midData b bMem).1 (Ne.symm (midData b bMem).2.2))) rightFresh
  let vertices := [u]++middle++[v]
  have length : vertices.length=n := by
    simp only [vertices,List.length_append,List.length_cons,List.length_nil]
    omega
  have first : vertices.head?=some u := by simp [vertices]
  have last : vertices.getLast?=some v := by
    change ([u]++middle++[v]).getLast?=some v
    rw [List.getLast?_append]
    rfl
  let p := IndexedPaths.ofList vertices fullSimple length
  refine ⟨p,IndexedPaths.ofList_first _ _ _ (by omega) _ first,
    IndexedPaths.ofList_last _ _ _ (by omega) _ last,?_⟩
  intro i
  have member : p.vertex i∈vertices := List.getElem_mem _
  rcases List.mem_append.mp member with before|atV
  · rcases List.mem_append.mp before with atU|mid
    · exact Or.inl (by simpa using atU)
    · exact Or.inr (Or.inr (midData _ mid).1)
  · exact Or.inr (Or.inl (by simpa using atV))

#print axioms Erdos556External.CliqueBridgePaths.between_ends
end Erdos556External.CliqueBridgePaths
