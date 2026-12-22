module
import all Erdos556External.UniformAlternating

/-! Private #556, Christian Hissibini.
Necessary allocator for the singleton-W branch of r85 C11-STABLES,
"Fermeture sur les sommets extérieurs", in the large-order variant.
The first actual common pool need only be nonempty; all remaining pools
have the full capacity. Its first representative is recruited and fixed
before the accepted injective selection is invoked. No matching or
anchors are provided as premises. The kernel exclusion remains OPEN.
-/
namespace Erdos556External.CliqueKernelFixedPath
open Erdos556 CommonNeighbourPools DistinctRepresentatives
set_option autoImplicit false

private theorem select_one_small {V : Type} (n : Nat) (positive : 0<n)
    (choices : Fin n → List V) (distinct : ∀ i,(choices i).Nodup)
    (firstRoom : 0<(choices ⟨0,positive⟩).length)
    (otherRoom : ∀ i : Fin n,i.val≠0 → n≤(choices i).length) :
    ∃ chosen : Fin n → V,Function.Injective chosen ∧ ∀ i,chosen i∈choices i := by
  classical
  obtain ⟨first,firstIn,_⟩ := ThreeTransitions.chooseFresh (choices ⟨0,positive⟩) []
    (distinct _) (by simpa using firstRoom)
  let fixed := fun i : Fin n => if i.val=0 then some first else none
  have fixedDistinct : ∀ i j a,fixed i=some a → fixed j=some a → i=j := by
    intro i j a hi hj
    have zi : i.val=0 := by
      by_cases zero : i.val=0
      · exact zero
      · simp [fixed,zero] at hi
    have zj : j.val=0 := by
      by_cases zero : j.val=0
      · exact zero
      · simp [fixed,zero] at hj
    exact Fin.ext (zi.trans zj.symm)
  have fixedMember : ∀ i a,fixed i=some a → a∈choices i := by
    intro i a hi
    by_cases zero : i.val=0
    · have atZero : i=⟨0,positive⟩ := Fin.ext zero
      subst i
      have same : first=a := by simpa [fixed] using hi
      exact same ▸ firstIn
    · simp [fixed,zero] at hi
  have enough : ∀ i,fixed i=none → n≤(choices i).length := by
    intro i absent
    apply otherRoom i
    intro zero
    simp [fixed,zero] at absent
  obtain ⟨chosen,injective,inside,_⟩ := selectWithFixed n choices fixed distinct fixedDistinct fixedMember enough
  exact ⟨chosen,injective,inside⟩

theorem allocate {N g : Nat} (two : 2≤g) (colour : EdgeColouring N)
    (symmetric : ∀ x y,colour x y=colour y x) (red : Fin 3)
    (reserve : List (Fin N)) (distinct : reserve.Nodup)
    (W : Fin g → Fin N) (witnessesDistinct : Function.Injective W)
    (outside : ∀ i,∀ x∈reserve,W i≠x)
    (pools : ∀ i : Fin (g-1),(if i.val=0 then 1 else g-1)≤
      (common reserve colour red (W ⟨i.val,by omega⟩) (W ⟨i.val+1,by omega⟩)).length) :
    ∃ chain : OddReturn.ReservedChain (fun x y => colour x y=red) g,
      (∀ i,chain.witness i=W i) ∧ ∀ i,chain.anchor i∈reserve := by
  let choices := fun i : Fin (g-1) =>
    common reserve colour red (W ⟨i.val,by omega⟩) (W ⟨i.val+1,by omega⟩)
  have firstRoom : 0<(choices ⟨0,by omega⟩).length := by
    have bound := pools ⟨0,by omega⟩
    change 1≤(choices ⟨0,by omega⟩).length at bound
    omega
  have otherRoom : ∀ i : Fin (g-1),i.val≠0 → g-1≤(choices i).length := by
    intro i nonzero
    simpa [choices,nonzero] using pools i
  obtain ⟨anchor,anchorsDistinct,inside⟩ := select_one_small (g-1) (by omega) choices
    (fun _ => common_distinct _ _ _ _ _ distinct) firstRoom otherRoom
  refine ⟨{
    witness := W
    anchor := anchor
    witnessesDistinct := witnessesDistinct
    anchorsDistinct := anchorsDistinct
    disjoint := fun i j => outside i _ ((mem_common _ _ _ _ _ _).mp (inside j)).1
    enter := fun i => (common_transition _ _ symmetric _ _ _ _ (inside i)).1
    leave := fun i => (common_transition _ _ symmetric _ _ _ _ (inside i)).2
  },fun _ => rfl,fun i => ((mem_common _ _ _ _ _ _).mp (inside i)).1⟩

#print axioms Erdos556External.CliqueKernelFixedPath.allocate
end Erdos556External.CliqueKernelFixedPath
