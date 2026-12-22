module
import all Erdos556External.EvenPrefixForest

/-! Private #556, Christian Hissibini. Necessary final forest allocation:
fill only unused compatible vertices after selecting the seed and even
fragments. Unselected paths and the other seed are NOT kept banned.
Singleton components are explicit zero-edge paths. -/
namespace Erdos556External.ForestSingletonCompletion
open Erdos556 Erdos556Splices DistinctRepresentatives EvenPrefixForest
set_option autoImplicit false

theorem complete {N w used : Nat} (colour : EdgeColouring N) (c : Fin 3)
    (part : Fin N → Bool) (compatible : Bool) (stock : List (Fin N))
    (stockDistinct : stock.Nodup) (stockPart : ∀ x∈stock,part x=compatible)
    (components : List (List (Fin N))) (distinct : components.flatten.Nodup)
    (good : ∀ p∈components,p≠[] ∧ Chain (fun x y => colour x y=c) p ∧ EndpointPart part compatible p)
    (count : components.length≤w)
    (spent : (components.flatten.filter (fun x => decide (part x=compatible))).length≤used)
    (enough : used+(w-components.length)≤stock.length) :
    ∃ forest : List (List (Fin N)),forest.length=w ∧ forest.flatten.Nodup ∧
      forest.flatten.length=components.flatten.length+(w-components.length) ∧
      (∀ p∈forest,p≠[] ∧ Chain (fun x y => colour x y=c) p ∧ EndpointPart part compatible p) ∧
      forest.flatten⊆components.flatten++stock := by
  classical
  let free := available stock components.flatten
  have budget := DisjointSixPaths.removal_loss part compatible stock components.flatten stockDistinct stockPart used spent
  change stock.length≤free.length+used at budget
  have freeMany : w-components.length≤free.length := by omega
  let extras := free.take (w-components.length)
  have extraCount : extras.length=w-components.length := by simp [extras];omega
  have extraDistinct : extras.Nodup := (List.take_sublist _ _).nodup (stockDistinct.filter _)
  have extraData : ∀ x∈extras,x∈stock ∧ x∉components.flatten := by
    intro x hx
    exact (mem_available x stock components.flatten).mp (List.mem_of_mem_take hx)
  let forest := components++extras.map (fun x => [x])
  have flattened : forest.flatten=components.flatten++extras := by
    simp only [forest,List.flatten_append,PivotInterleaving.flatten_singletons]
  refine ⟨forest,?_,?_,?_,?_,?_⟩
  · simp only [forest,List.length_append,List.length_map,extraCount]
    omega
  · rw [flattened]
    exact List.nodup_append.mpr ⟨distinct,extraDistinct,
      fun x hx y hy equal => (extraData y hy).2 (equal ▸ hx)⟩
  · rw [flattened,List.length_append,extraCount]
  · intro p hp
    rcases List.mem_append.mp hp with previous|singleton
    · exact good p previous
    · obtain ⟨x,hx,equal⟩ := List.mem_map.mp singleton
      rw [←equal]
      refine ⟨by simp,.single x,?_⟩
      intro y endpoint
      have same : x=y := by
        rcases endpoint with first|last
        · simpa using first
        · simpa using last
      simpa only [←same] using stockPart x (extraData x hx).1
  · rw [flattened]
    intro x hx
    rcases List.mem_append.mp hx with previous|new
    · exact List.mem_append_left _ previous
    · exact List.mem_append_right _ (extraData x new).1

#print axioms Erdos556External.ForestSingletonCompletion.complete
end Erdos556External.ForestSingletonCompletion
