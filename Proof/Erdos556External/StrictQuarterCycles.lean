module
import all Erdos556External.BondyDegreeCount
import all Erdos556External.DenseCycleInsertion
import all RamseyC9.BrandtNine
import Mathlib.Tactic.Ring

/-! Private #556, Christian Hissibini.
Only the strict-quarter part is targeted. No Brandt1997 near-quarter
theorem, bipartite exception classification, or order enumeration is used.
The Hamiltonian step uses C_(n-1), actual vertex deletion, and a majority
of contacts. The nonspanning step reuses the accepted GENERIC C9 theorem
exists_low_degree_outside_longest_cycle, with its actual unrestricted type.
Named consumer: the exterior FG cap in orders 2m through 4m.
-/
namespace Erdos556External.StrictQuarterCycles
open RamseyC9 ExteriorBlockReduction BondyDegreeCount DenseCycleInsertion
set_option autoImplicit false

private theorem map_labels {α : Type} (xs : List α) :
    (List.finRange xs.length).map (inList xs)=xs := by
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    simp [inList]

private theorem delete_cycle {n c : Nat} (G : Graph n)
    (cycle : Fin c → Fin n) (injective : Function.Injective cycle)
    (rim : ∀ i,G.Adj (cycle i) (cycle (cycleStep i 1)))
    (v : Fin n) (outside : ∀ i,v ≠ cycle i) :
    ∃ (p : Nat) (labels : Fin p → Fin n),p=n-1 ∧ Function.Injective labels ∧
      ContainsExact (G.induced labels) c ∧
      G.edgeCount=(G.induced labels).edgeCount+G.degreeIn (List.finRange n) v := by
  classical
  let rest := (List.finRange n).erase v
  let labels := inList rest
  have size : rest.length=n-1 := by
    simp only [rest,List.length_erase_of_mem (List.mem_finRange v),List.length_finRange]
  have distinct : Function.Injective labels := inList_injective _ ((List.nodup_finRange n).erase _)
  have covered (i : Fin c) : ∃ j,labels j=cycle i := by
    apply exists_inList_of_mem
    exact (List.mem_erase_of_ne (outside i).symm).mpr (List.mem_finRange _)
  let order (i : Fin c) := Classical.choose (covered i)
  have onOrder (i : Fin c) : labels (order i)=cycle i := Classical.choose_spec (covered i)
  have edgeCount : (G.induced labels).edgeCount=G.edgeCountIn rest := by
    rw [← Graph.edgeCountIn_finRange,G.edgeCountIn_induced,map_labels]
  refine ⟨rest.length,labels,size,distinct,⟨order,?_,?_⟩,?_⟩
  · intro a b same
    apply injective
    exact (onOrder a).symm.trans ((congrArg labels same).trans (onOrder b))
  · intro i
    change G.Adj (labels (order i)) (labels (order (cycleStep i 1)))
    rw [onOrder,onOrder]
    exact rim i
  · rw [edgeCount,← G.edgeCountIn_finRange]
    exact G.edgeCountIn_erase (List.mem_finRange v)

private theorem density_after_deletion (n e d : Nat) (positive : 1 ≤ n)
    (density : n*n < 4*(e+d)) (low : 2*d ≤ n-1) :
    (n-1)*(n-1) < 4*e := by
  have predecessor : n-1+1=n := by omega
  have square : n*n=(n-1)*(n-1)+2*(n-1)+1 := by
    calc
      _ = (n-1+1)*(n-1+1) := by rw [predecessor]
      _ = _ := by ring
  omega

private theorem sole_exterior {n c : Nat} (G : Graph n)
    (cycle : Fin c → Fin n) (injective : Function.Injective cycle) (size : n=c+1) :
    ∃ v,(∀ i,v ≠ cycle i) ∧
      G.degreeIn (List.finRange n) v=G.neighbourCountOn cycle v := by
  classical
  obtain ⟨outside,nd,fresh,cover,permutation,total⟩ := Graph.partition_around cycle injective
  have one : outside.length=1 := by omega
  obtain ⟨v,eq⟩ := List.length_eq_one_iff.mp one
  have out : ∀ i,v ≠ cycle i := fresh v (by rw [eq];simp)
  have count := permutation.countP_eq (fun x => decide (G.Adj v x))
  change G.degreeIn (List.finRange n) v=G.degreeIn (outside++(List.finRange c).map cycle) v at count
  rw [eq,G.degreeIn_append,G.cycle_degree_eq_contacts] at count
  have zero : G.degreeIn [v] v=0 := by
    simp [Graph.degreeIn,G.loopless]
  rw [zero,Nat.zero_add] at count
  exact ⟨v,out,count⟩

theorem hamiltonian_strict_quarter : ∀ {n : Nat} (G : Graph n),
    ContainsExact G n → n*n < 4*G.edgeCount →
    ∀ k,3 ≤ k → k ≤ n → ContainsExact G k := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro G hamilton density k three upper
    by_cases full : k=n
    · exact full ▸ hamilton
    have four : 4 ≤ n := by omega
    obtain ⟨cycle,injective,rim⟩ := hamilton
    obtain ⟨shortCycle,shortDistinct,shortRim⟩ :=
      hamiltonian_predecessor_cycle G four cycle injective rim density
    obtain ⟨v,outside,contactDegree⟩ := sole_exterior G shortCycle shortDistinct (by omega)
    by_cases low : 2*G.degreeIn (List.finRange n) v ≤ n-1
    · obtain ⟨p,labels,size,distinct,smallerCycle,count⟩ :=
        delete_cycle G shortCycle shortDistinct shortRim v outside
      have dense : p*p < 4*(G.induced labels).edgeCount := by
        have h := density_after_deletion n (G.induced labels).edgeCount _ (by omega) (by rw [← count];exact density) low
        exact (congrArg (fun x => x*x) size).symm ▸ h
      have hamiltonSmaller : ContainsExact (G.induced labels) p := size.symm ▸ smallerCycle
      exact exact_cycle_of_induced G labels distinct
        (ih p (by omega) (G.induced labels) hamiltonSmaller dense k three (by omega))
    · exact cycles_from_majority_contacts G shortCycle shortDistinct shortRim v outside
        (by rw [← contactDegree];omega) k three (by omega)

theorem strict_quarter_cycle_interpolation : ∀ {n : Nat} (G : Graph n),
    n*n < 4*G.edgeCount → ∀ k,3 ≤ k → G.HasCycleAtLeast k → ContainsExact G k := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro G density k three long
    let P (c : Nat) := k ≤ c ∧ ∃ cycle : Fin c → Fin n,Function.Injective cycle ∧
      ∀ i,G.Adj (cycle i) (cycle (cycleStep i 1))
    obtain ⟨c,⟨lower,cycle,injective,rim⟩,maximal⟩ :=
      exists_maximal_nat_of_bound P n long (by
        intro c witness
        obtain ⟨_,labels,distinct,_⟩ := witness
        exact VertexSubset.order_le ⟨c,labels,distinct⟩)
    have size : c ≤ n := VertexSubset.order_le ⟨c,cycle,injective⟩
    by_cases spanning : c=n
    · subst c
      exact hamiltonian_strict_quarter G ⟨cycle,injective,rim⟩ density k three lower
    have longest : ¬ G.HasCycleAtLeast (c+1) := by
      rintro ⟨d,hd,labels,distinct,steps⟩
      have cap := maximal d (show P d from ⟨by omega,labels,distinct,steps⟩)
      omega
    obtain ⟨v,outside,low⟩ := G.exists_low_degree_outside_longest_cycle cycle
      (by omega) injective rim longest (by omega)
    obtain ⟨p,labels,smaller,distinct,smallerCycle,count⟩ :=
      delete_cycle G cycle injective rim v outside
    have dense : p*p < 4*(G.induced labels).edgeCount := by
      have h := density_after_deletion n (G.induced labels).edgeCount _ (by omega) (by rw [← count];exact density) (by omega)
      exact (congrArg (fun x => x*x) smaller).symm ▸ h
    obtain ⟨order,orderDistinct,orderRim⟩ := smallerCycle
    exact exact_cycle_of_induced G labels distinct (ih p (by omega) (G.induced labels) dense k three
      ⟨c,lower,order,orderDistinct,orderRim⟩)

#check hamiltonian_strict_quarter
#print axioms hamiltonian_strict_quarter
#check strict_quarter_cycle_interpolation
#print axioms strict_quarter_cycle_interpolation
end Erdos556External.StrictQuarterCycles

