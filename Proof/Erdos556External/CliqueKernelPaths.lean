module
import all Erdos556External.UniformAlternating
import all Erdos556External.PathCyclePrimitives

/-! Private #556, Christian Hissibini.
Necessary real paths for r85 C11-STABLES, "Coupes entre deux cliques"
and "Fermeture sur les sommets extérieurs". Paths retain both physical
supports and prescribed ends. The global stable-set cap remains OPEN.
-/
namespace Erdos556External.CliqueKernelPaths
open Erdos556 CommonNeighbourPools
set_option autoImplicit false

theorem between {N g : Nat} (two : 2≤g) (colour : EdgeColouring N)
    (symmetric : ∀ x y,colour x y=colour y x) (c : Fin 3)
    (family reserve : List (Fin N)) (familyND : family.Nodup) (reserveND : reserve.Nodup)
    (room : g≤family.length) (apart : ∀ u∈family,∀ x∈reserve,u≠x)
    (pools : ∀ u∈family,∀ v∈family,u≠v → g-1≤(common reserve colour c u v).length)
    (u v : Fin N) (uIn : u∈family) (vIn : v∈family) (different : u≠v) :
    ∃ p : OddWindows.Path (fun x y => colour x y=c) (2*g-1),
      p.vertex ⟨0,by omega⟩=u ∧ p.vertex ⟨2*g-2,by omega⟩=v ∧
      ∀ i,p.vertex i∈family ∨ p.vertex i∈reserve := by
  obtain ⟨order,nd,size,inside,first,last⟩ := UniformAlternating.prescribed_order
    family familyND g two room u v uIn vIn different
  obtain ⟨chain,witnessEq,anchorIn⟩ := UniformAlternating.allocate_chain (by omega : 0<g)
    reserve order reserveND nd size colour symmetric c
    (fun x hx y hy => apart x (inside hx) y hy)
    (fun x hx y hy ne => pools x (inside hx) y (inside hy) ne)
  have witnessIn : ∀ i,chain.witness i∈family := by
    intro i
    rw [witnessEq]
    exact inside (List.getElem_mem _)
  refine ⟨chain.path,?_,?_,?_⟩
  · rw [chain.first (by omega),witnessEq]
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega)] at first
    exact Option.some.inj first
  · rw [chain.last (by omega),witnessEq]
    rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega)] at last
    simpa only [size] using Option.some.inj last
  · intro i
    change OddReturn.alternatingVertex chain.witness chain.anchor i∈family ∨
      OddReturn.alternatingVertex chain.witness chain.anchor i∈reserve
    unfold OddReturn.alternatingVertex
    split
    · exact Or.inl (witnessIn _)
    · exact Or.inr (anchorIn _)

theorem complete_cut_between {N g : Nat} (two : 2≤g) (colour : EdgeColouring N)
    (symmetric : ∀ x y,colour x y=colour y x) (c : Fin 3)
    (A B : List (Fin N)) (aND : A.Nodup) (bND : B.Nodup)
    (roomA : g≤A.length) (roomB : g-1≤B.length)
    (apart : ∀ u∈A,∀ x∈B,u≠x)
    (cut : ∀ u∈A,∀ x∈B,colour u x=c)
    (u v : Fin N) (uIn : u∈A) (vIn : v∈A) (different : u≠v) :
    ∃ p : OddWindows.Path (fun x y => colour x y=c) (2*g-1),
      p.vertex ⟨0,by omega⟩=u ∧ p.vertex ⟨2*g-2,by omega⟩=v ∧
      ∀ i,p.vertex i∈A ∨ p.vertex i∈B := by
  apply between two colour symmetric c A B aND bND roomA apart _ u v uIn vIn different
  intro x hx y hy _
  have full : common B colour c x y=B := by
    apply List.filter_eq_self.mpr
    intro z hz
    simp [cut x hx z hz,cut y hy z hz]
  rw [full]
  exact roomB

theorem no_green_side {N m : Nat} (two : 2≤m) (colour : EdgeColouring N)
    (symmetric : ∀ x y,colour x y=colour y x) (green : Fin 3)
    (A B : List (Fin N)) (aND : A.Nodup) (bND : B.Nodup)
    (roomA : m≤A.length) (roomB : m≤B.length)
    (apart : ∀ u∈A,∀ x∈B,u≠x)
    (cut : ∀ u∈A,∀ x∈B,colour u x=green)
    (cycleFree : ¬MonochromaticCycle (2*m+1) colour)
    (w : Fin N) (outsideA : w∉A) (outsideB : w∉B) :
    (∀ x∈A,colour w x≠green) ∨ (∀ x∈B,colour w x≠green) := by
  classical
  by_cases absentA : ∀ x∈A,colour w x≠green
  · exact Or.inl absentA
  by_cases absentB : ∀ x∈B,colour w x≠green
  · exact Or.inr absentB
  obtain ⟨x,failedA⟩ := Classical.not_forall.mp absentA
  have hx : x∈A := by
    apply Classical.byContradiction
    intro outside
    exact failedA (fun member => False.elim (outside member))
  have first : colour w x=green := by
    apply Classical.byContradiction
    intro different
    exact failedA (fun _ => different)
  obtain ⟨y,failedB⟩ := Classical.not_forall.mp absentB
  have hy : y∈B := by
    apply Classical.byContradiction
    intro outside
    exact failedB (fun member => False.elim (outside member))
  have last : colour w y=green := by
    apply Classical.byContradiction
    intro different
    exact failedB (fun _ => different)
  obtain ⟨i,hi,atI⟩ := List.getElem_of_mem hx
  obtain ⟨j,hj,atJ⟩ := List.getElem_of_mem hy
  let P := BoolDomainTransport.label A
  let Q := BoolDomainTransport.label B
  let G := RamseyC9.colourGraph colour symmetric green
  have awayA : ∀ i,P i≠w := by
    intro k eq
    exact outsideA (eq ▸ List.getElem_mem k.isLt)
  have awayB : ∀ i,Q i≠w := by
    intro k eq
    exact outsideB (eq ▸ List.getElem_mem k.isLt)
  obtain ⟨vertices,injective,rim⟩ := PathCyclePrimitives.opposite_attachment_cycle two G P Q
    (BoolDomainTransport.label_injective A aND) (BoolDomainTransport.label_injective B bND)
    (fun i j => apart _ (List.getElem_mem _) _ (List.getElem_mem _))
    (fun i j => ⟨apart _ (List.getElem_mem _) _ (List.getElem_mem _),
      cut _ (List.getElem_mem _) _ (List.getElem_mem _)⟩)
    roomA roomB w awayA awayB ⟨i,hi⟩ ⟨j,hj⟩
    (by change w≠A[i] ∧ colour w A[i]=green;rw [atI];exact ⟨fun eq => outsideA (eq ▸ hx),first⟩)
    (by change B[j]≠w ∧ colour B[j] w=green;rw [atJ];exact ⟨fun eq => outsideB (eq ▸ hy),(symmetric y w).trans last⟩)
  exact False.elim (cycleFree ⟨vertices,injective,green,fun k => (rim k).2⟩)

#print axioms Erdos556External.CliqueKernelPaths.between
#print axioms Erdos556External.CliqueKernelPaths.complete_cut_between
#print axioms Erdos556External.CliqueKernelPaths.no_green_side
end Erdos556External.CliqueKernelPaths
