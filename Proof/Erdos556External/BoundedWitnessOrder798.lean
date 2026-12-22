module
import all Erdos556External.ExactWitnessOrder798
import all Erdos556External.WeakTailBound

/-! Private #556, Christian Hissibini.
r85,798 profile recruitment: prescribed exact-m order with at most304
weak intervals, deduced from the actual band codegrees, robust core and
minimum-weak reversal argument. The internal tail bound is152; the exported
interface retains the manuscript's weaker304 budget. Parity marks, anchor
allocation and the separated branch remain separate obligations.
-/
namespace Erdos556External.BoundedWitnessOrder798

open Erdos556 Erdos556Splices CommonNeighbourPools ReserveWindow798 LowBandStructure798
open TriangleFreeBound OptimalWitnessOrder WeakTails

theorem band_caps {N : Nat} (m : Nat) (lower : 798 ≤ m) (upper : m ≤ 1322)
    (vertices family : List (Fin N)) (colour : EdgeColouring N) (c : Fin 3)
    (band : ∀ u ∈ family,1000*vertices.length ≤
      2000*(neighbours vertices colour c u).length+740*m)
    (cutOrder : 2*(minimumOrder m+134) ≤ vertices.length) :
    IndependenceBound (Strong vertices colour c 306) family 2 ∧
      IndependenceBound (Strong vertices colour c (m+1)) family 16 := by
  have bounds := IncidenceBands.band_independence_798 m lower upper vertices family colour c band cutOrder
  constructor
  · intro xs subset distinct independent
    apply bounds.2 xs subset distinct
    intro u hu v hv different large
    exact independent u hu v hv different ⟨different,large⟩
  · intro xs subset distinct independent
    apply bounds.1 xs subset distinct
    intro u hu v hv different large
    exact independent u hu v hv different ⟨different,large⟩

theorem exists_order_budget304 {N : Nat} (m : Nat) (lower : 798 ≤ m) (upper : m ≤ 1322)
    (vertices family : List (Fin N)) (colour : EdgeColouring N) (c : Fin 3)
    (distinct : family.Nodup) (enough : m ≤ family.length)
    (band : ∀ u ∈ family,1000*vertices.length ≤
      2000*(neighbours vertices colour c u).length+740*m)
    (cutOrder : 2*(minimumOrder m+134) ≤ vertices.length)
    (connected : LowBandDichotomy798.ThreeConnected (Strong vertices colour c 306) family)
    (u v : Fin N) (hu : u ∈ family) (hv : v ∈ family) (different : u ≠ v) :
    ∃ order : List (Fin N), order.Nodup ∧
      Chain (Strong vertices colour c 306) order ∧ order.length=m ∧ order ⊆ family ∧
      order.head?=some u ∧ order.getLast?=some v ∧
      weakCount (weakOf (Strong vertices colour c (m+1))) order ≤ 304 := by
  obtain ⟨initial,initialDistinct,initialChain,size,subset,first,last⟩ :=
    ExactWitnessOrder798.exists_exact_order m lower upper vertices family colour c distinct enough
      band cutOrder connected u v hu hv different
  have symmetric (threshold : Nat) : ∀ {x y},
      Strong vertices colour c threshold x y → Strong vertices colour c threshold y x := by
    intro x y h
    exact ⟨h.1.symm,by rw [← common_symm vertices colour c x y]; exact h.2⟩
  have irrefl : ∀ x,¬ Strong vertices colour c (m+1) x x := fun _ h => h.1 rfl
  have allowed : ∀ {x y},Strong vertices colour c (m+1) x y → Strong vertices colour c 306 x y := by
    intro x y h
    exact ⟨h.1,Nat.le_trans (by omega) h.2⟩
  have caps := band_caps m lower upper vertices family colour c band cutOrder
  have lowCap : IndependenceBound (Strong vertices colour c 306) initial 2 := by
    intro xs inInitial distinct independent
    exact caps.1 xs (List.Subset.trans inInitial subset) distinct independent
  have highCap : IndependenceBound (Strong vertices colour c (m+1)) initial 16 := by
    intro xs inInitial distinct independent
    exact caps.2 xs (List.Subset.trans inInitial subset) distinct independent
  have initialGood : Good (Strong vertices colour c 306) initial u v initial :=
    ⟨List.Perm.refl _,⟨initialDistinct,initialChain⟩,first,last⟩
  obtain ⟨order,good,budget⟩ := WeakTailBound.exists_bounded_order
    (Strong vertices colour c 306) (Strong vertices colour c (m+1))
    (symmetric 306) (symmetric (m+1)) irrefl allowed initial u v ⟨initial,initialGood⟩ 16 lowCap highCap
  rw [triangle_bound_16] at budget
  refine ⟨order,good.2.1.1,good.2.1.2,good.1.length_eq.trans size,?_,good.2.2.1,good.2.2.2,by omega⟩
  intro x hx
  exact subset (good.1.mem_iff.mp hx)

#check band_caps
#print axioms band_caps
#check exists_order_budget304
#print axioms exists_order_budget304

end Erdos556External.BoundedWitnessOrder798
