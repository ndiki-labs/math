module
import all Erdos556External.FourCycleBootstrap
import all Erdos556External.MaximalCycleWindows
import all Erdos556External.ConsecutiveCycleDescent
import all Erdos556.DistinctRepresentatives

/-! Private #556, Christian Hissibini. Recruit an actual maximal cycle
from arbitrary two-graph pair covers, using only a sufficient C4 seed.
No maximal cycle or its maximum length is supplied. WIP pending replay.
-/
namespace Erdos556External.MaximalCycleRecruitment
open RamseyC9 ExteriorBlockReduction Erdos556.DistinctRepresentatives
set_option autoImplicit false

theorem maximal_cycle_from_order_at_least_nine {N : Nat} (nine : 9≤N) (G H : Graph N)
    (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y) :
    ∃ L,4≤L ∧ L≤N ∧ (ContainsExact G L ∨ ContainsExact H L) ∧
      (¬G.HasCycleAtLeast (L+1)) ∧ (¬H.HasCycleAtLeast (L+1)) := by
  classical
  let admissible := fun L => 4≤L ∧ (ContainsExact G L ∨ ContainsExact H L)
  have seed : ∃ L,admissible L :=
    ⟨4,by omega,FourCycleBootstrap.four_cycle_from_order_at_least_nine nine G H covers⟩
  have bound : ∀ L,admissible L → L≤N := by
    intro L data
    rcases data.2 with ⟨vertices,distinct,_⟩ | ⟨vertices,distinct,_⟩
    · exact VertexSubset.order_le ⟨L,vertices,distinct⟩
    · exact VertexSubset.order_le ⟨L,vertices,distinct⟩
  obtain ⟨L,data,largest⟩ := exists_maximal_nat_of_bound admissible N seed bound
  refine ⟨L,data.1,bound L data,data.2,?_,?_⟩
  · rintro ⟨k,above,vertices,distinct,rim⟩
    have cap := largest k (show admissible k from ⟨by omega,Or.inl ⟨vertices,distinct,rim⟩⟩)
    omega
  · rintro ⟨k,above,vertices,distinct,rim⟩
    have cap := largest k (show admissible k from ⟨by omega,Or.inr ⟨vertices,distinct,rim⟩⟩)
    omega

noncomputable def exterior {N L : Nat} (cycle : Fin L → Fin N) : List (Fin N) :=
  available (List.finRange N) ((List.finRange L).map cycle)

private theorem actual_exterior_data {N L : Nat} (cycle : Fin L → Fin N)
    (distinct : Function.Injective cycle) :
    (exterior cycle).Nodup ∧ L+(exterior cycle).length=N ∧
      ∀ x∈exterior cycle,∀ j,x≠cycle j := by
  classical
  let core := (List.finRange L).map cycle
  have coreDistinct : core.Nodup := List.pairwise_map.mpr
    ((List.nodup_finRange L).imp (fun different equal => different (distinct equal)))
  have exteriorDistinct : (exterior cycle).Nodup := (List.nodup_finRange N).filter _
  have outside : ∀ x∈exterior cycle,x∉core := by
    intro x inside
    exact ((mem_available x (List.finRange N) core).mp inside).2
  have combined : (core++exterior cycle).Nodup := List.nodup_append.mpr
    ⟨coreDistinct,exteriorDistinct,fun x xIn y yIn equal => outside y yIn (equal ▸ xIn)⟩
  have upper := combined.length_le_of_subset
    (show core++exterior cycle⊆List.finRange N from fun _ _ => List.mem_finRange _)
  have lower := available_budget (List.finRange N) core (List.nodup_finRange N)
  have length : core.length=L := by simp [core]
  simp only [List.length_append,List.length_finRange,length] at upper
  simp only [List.length_finRange] at lower
  change N≤(exterior cycle).length+core.length at lower
  refine ⟨exteriorDistinct,by omega,?_⟩
  intro x xIn j equal
  exact outside x xIn (List.mem_map.mpr ⟨j,List.mem_finRange j,equal.symm⟩)

theorem frame_from_no_consecutive_cycles {m : Nat} (six : 6≤m)
    (G H : Graph (3*m+1)) (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    (noGodd : ¬ContainsExact G (2*m+1)) (noHodd : ¬ContainsExact H (2*m+1))
    (noGeven : ¬ContainsExact G (2*m+2)) (noHeven : ¬ContainsExact H (2*m+2)) :
    ∃ (L : Nat) (cycle : Fin L → Fin (3*m+1)),
      4≤L ∧ L≤2*m ∧ Function.Injective cycle ∧
      (¬G.HasCycleAtLeast (L+1)) ∧ (¬H.HasCycleAtLeast (L+1)) ∧
      (exterior cycle).Nodup ∧ L+(exterior cycle).length=3*m+1 ∧
      m+1≤(exterior cycle).length ∧ (∀ x∈exterior cycle,∀ i,x≠cycle i) ∧
      (((∀ i,G.Adj (cycle i) (cycle (cycleStep i 1))) ∧
        ∀ u∈exterior cycle,∀ v∈exterior cycle,u≠v → ∀ base : Fin L,
          ∃ j : Fin 4,H.Adj u (cycle (cycleStep base j.val)) ∧ H.Adj v (cycle (cycleStep base j.val))) ∨
       ((∀ i,H.Adj (cycle i) (cycle (cycleStep i 1))) ∧
        ∀ u∈exterior cycle,∀ v∈exterior cycle,u≠v → ∀ base : Fin L,
          ∃ j : Fin 4,G.Adj u (cycle (cycleStep base j.val)) ∧ G.Adj v (cycle (cycleStep base j.val)))) := by
  classical
  obtain ⟨L,four,_,actual,maxG,maxH⟩ := maximal_cycle_from_order_at_least_nine (by omega) G H covers
  have cap : L≤2*m := by
    apply Classical.byContradiction
    intro bad
    have shortened := ConsecutiveCycleDescent.pair_from_long_cycle (m:=m) (k:=L) (by omega) G H covers (by omega) actual
    rcases shortened with odd | even
    · exact odd.elim noGodd noHodd
    · exact even.elim noGeven noHeven
  have build (cycle : Fin L → Fin (3*m+1)) (distinct : Function.Injective cycle)
      (rim : (∀ i,G.Adj (cycle i) (cycle (cycleStep i 1))) ∨
             (∀ i,H.Adj (cycle i) (cycle (cycleStep i 1)))) :
      ∃ (L : Nat) (cycle : Fin L → Fin (3*m+1)),
        4≤L ∧ L≤2*m ∧ Function.Injective cycle ∧
        (¬G.HasCycleAtLeast (L+1)) ∧ (¬H.HasCycleAtLeast (L+1)) ∧
        (exterior cycle).Nodup ∧ L+(exterior cycle).length=3*m+1 ∧
        m+1≤(exterior cycle).length ∧ (∀ x∈exterior cycle,∀ i,x≠cycle i) ∧
        (((∀ i,G.Adj (cycle i) (cycle (cycleStep i 1))) ∧
          ∀ u∈exterior cycle,∀ v∈exterior cycle,u≠v → ∀ base : Fin L,
            ∃ j : Fin 4,H.Adj u (cycle (cycleStep base j.val)) ∧ H.Adj v (cycle (cycleStep base j.val))) ∨
         ((∀ i,H.Adj (cycle i) (cycle (cycleStep i 1))) ∧
          ∀ u∈exterior cycle,∀ v∈exterior cycle,u≠v → ∀ base : Fin L,
            ∃ j : Fin 4,G.Adj u (cycle (cycleStep base j.val)) ∧ G.Adj v (cycle (cycleStep base j.val)))) := by
    obtain ⟨exteriorDistinct,total,outside⟩ := actual_exterior_data cycle distinct
    refine ⟨L,cycle,four,cap,distinct,maxG,maxH,exteriorDistinct,total,by omega,outside,?_⟩
    rcases rim with first | second
    · refine Or.inl ⟨first,?_⟩
      intro u uIn v vIn different base
      exact MaximalCycleWindows.four_consecutive_have_common_complement_neighbour four G H covers
        cycle distinct first maxG u v (fun i => Ne.symm (outside u uIn i))
        (fun i => Ne.symm (outside v vIn i)) different base
    · refine Or.inr ⟨second,?_⟩
      intro u uIn v vIn different base
      exact MaximalCycleWindows.four_consecutive_have_common_complement_neighbour four H G
        (fun x y different => (covers x y different).symm) cycle distinct second maxH u v
        (fun i => Ne.symm (outside u uIn i)) (fun i => Ne.symm (outside v vIn i)) different base
  rcases actual with ⟨cycle,distinct,rim⟩ | ⟨cycle,distinct,rim⟩
  · exact build cycle distinct (Or.inl rim)
  · exact build cycle distinct (Or.inr rim)

#check maximal_cycle_from_order_at_least_nine
#print axioms maximal_cycle_from_order_at_least_nine
#check frame_from_no_consecutive_cycles
#print axioms frame_from_no_consecutive_cycles
end Erdos556External.MaximalCycleRecruitment
