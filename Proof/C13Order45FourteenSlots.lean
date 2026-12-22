module
import all C13Order45ChordRoutes

/-! Christian Hissibini, private. A fourteen-edge return limits
each exterior row to four contacts on the return itself. -/
namespace Erdos556External.C13Order45FourteenSlots

open RamseyC12 C13PathsOnDisjointSets C13CliqueRestrictedEar
open C13ColourSmallCliqueReturns (Triangular)
open C13SmallCliquePhysicalCut (exterior)
open C13SmallCliqueEarGeometry (slots witnessed separated)
open C13SmallCliqueMarkedBlocks (threshold)
open C12ShortCircumference (relation)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem witness : ∀ w : Fin 2, ∀ A∈(Finset.range 15).powersetCard 5,
    ∃ i∈A,∃ j∈A,i+3≤j ∧ (j-i≤8-w.val ∨ j-i=11) := by
  decide +kernel

theorem cap {n : Nat} {G : Graph n} (T : Triangular G) (kind : T.a=0 ∨ T.a=1)
    (length : T.route.length=14) {z : Fin n} (out : z∈exterior T)
    (avoid : ¬G.ContainsCycle 13) : (slots T.route z).card≤4 := by
  classical
  by_contra! large
  obtain ⟨A,part,size⟩ := Finset.exists_subset_card_eq (by omega : 5≤(slots T.route z).card)
  have atLine : A⊆Finset.range 15 := by
    intro i hi
    obtain ⟨j,rfl,_⟩ := (witnessed T.route z i).mp (part hi)
    exact Finset.mem_range.mpr (by have := j.isLt;omega)
  let k : Fin 2 := if T.a=0 then 1 else 0
  have kEq : threshold T.a=8+k.val := by
    rcases kind with eq|eq <;> simp only [k,eq] <;> decide
  have offClique := (earOld% C13SmallCliqueCoreDebits Erdos556External.C13SmallCliqueCoreDebits.out_clique) out
  have offLine := (earOld% C13SmallCliqueCoreDebits Erdos556External.C13SmallCliqueCoreDebits.off_path) out
  obtain ⟨i,hi,j,hj,left,short|distance⟩ := witness k A (Finset.mem_powersetCard.mpr ⟨atLine,size⟩)
  · have bound := separated T.route offClique offLine (part hi) (part hj) left
    omega
  obtain ⟨i,rfl,first⟩ := (witnessed T.route z i).mp (part hi)
  obtain ⟨j,rfl,last⟩ := (witnessed T.route z j).mp (part hj)
  obtain ⟨P⟩ := C13Order45ChordRoutes.line T i j
  let point : On (relation G) 0 z z {z} :=
    ⟨RamseyC9.Graph.SimplePath.single (relation G) z,fun _=>rfl⟩
  have apart : Disjoint (Set.range T.route.route.path.vertex) ({z} : Set (Fin n)) := by
    apply Set.disjoint_left.mpr
    intro u uLine uPoint
    have eq : u=z := uPoint
    exact offLine (eq ▸ uLine)
  let sealed := connect P point apart ((relation G).symmetric last)
  have cycle := closes G sealed first
  have len : C13Order45ChordRoutes.distance i.val j.val+1+0+1=13 := by
    unfold C13Order45ChordRoutes.distance
    omega
  exact avoid (len ▸ cycle)

#print axioms cap
end Erdos556External.C13Order45FourteenSlots
