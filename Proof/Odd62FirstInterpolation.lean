module
import all Odd62FirstLongCycle
import all Odd62FourOrders

/-! The dense first-order family is the actual induced graph. Once the
long cycle has been found, only the near-quarter interpolation remains. -/
namespace Erdos556External.Odd62FirstInterpolation

open Erdos556 RamseyC9 Odd62Ramp
open Odd62ShortRemaining (FirstBipartite)
open Odd62FourOrders (HighSurplusConnectivity)
set_option autoImplicit false

def Interpolation (m : Nat) : Prop :=
  ∀ (n : Nat),n=4*m+1 → ∀ G : Graph n,4*m*m+2≤G.edgeCount →
    ¬G.Bipartite → G.HasCycleAtLeast (2*m+1) → G.HasCycleLength (2*m+1)

theorem first_bipartite {m : Nat} (lo : 62≤m)
    (interpolation : Interpolation m) : FirstBipartite m := by
  classical
  intro colour sym c absence K size
  let G := colourGraph colour sym c
  let label : Fin K.vertices.length → Fin (8*m+1) := fun i=>K.vertices[i.val]
  have injective : Function.Injective label := by
    intro i j equal
    exact Fin.ext (K.distinct.eq_of_getElem_eq i.isLt j.isLt equal)
  let V := {v : Fin (8*m+1) // v∈K.vertices}
  let embed : Fin K.vertices.length → V := fun i=>⟨label i,List.getElem_mem i.isLt⟩
  have embedInjective : Function.Injective embed :=
    fun _ _ equal=>injective (congrArg Subtype.val equal)
  have onto : Function.Surjective embed := by
    intro v
    obtain ⟨i,inside,same⟩ := List.mem_iff_getElem.mp v.property
    exact ⟨⟨i,inside⟩,Subtype.ext same⟩
  let eq := Equiv.ofBijective embed ⟨embedInjective,onto⟩
  have listed : (List.finRange K.vertices.length).map label=K.vertices := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp only [List.getElem_map,List.getElem_finRange,label]
      rfl
  have edges : (G.induced label).edgeCount=G.edgeCountIn K.vertices := by
    rw [←Graph.edgeCountIn_finRange,G.edgeCountIn_induced,listed]
  have dense : 4*m*m+2≤(G.induced label).edgeCount := by
    rw [edges]
    have h := K.above
    rw [size,Odd62Ramp.first] at h
    exact h
  by_cases bip : (G.induced label).Bipartite
  · obtain ⟨part,proper⟩ := bip
    refine ⟨part ∘ eq.symm,?_⟩
    intro x y colourEdge different
    apply proper
    change G.Adj (label (eq.symm x)) (label (eq.symm y))
    have physical (z : V) : label (eq.symm z)=z.val := congrArg Subtype.val (eq.apply_symm_apply z)
    rw [physical,physical]
    exact ⟨fun h=>different (Subtype.ext h),colourEdge⟩
  exfalso
  have wide : (G.induced label).HasCycleAtLeast (2*m+1) := by
    have bound := Odd62FirstLongCycle.edge_count_of_short_circumference (by omega : 2≤m)
      (G.induced label)
    by_contra noLong
    have h := bound noLong
    have budget : m*(K.vertices.length-1)=4*m*m := by
      rw [size,show 4*m+1-1=4*m by omega]
      ring
    rw [budget] at h
    omega
  have exactCycle := interpolation K.vertices.length size (G.induced label) dense bip wide
  obtain ⟨vertices,distinct,edges⟩ := ExteriorBlockReduction.exact_cycle_of_induced G label injective exactCycle
  exact absence ⟨vertices,distinct,c,fun i=>(edges i).2⟩

theorem ramsey125 (interpolation : Interpolation 62) (head : HighSurplusConnectivity 62) :
    RamseyProperty 125 497 :=
  Odd62FourOrders.ramsey125_from_connectivity (first_bipartite (by decide) interpolation) head

theorem ramsey127 (interpolation : Interpolation 63) (head : HighSurplusConnectivity 63) :
    RamseyProperty 127 505 :=
  Odd62FourOrders.ramsey127_from_connectivity (first_bipartite (by decide) interpolation) head

#print axioms first_bipartite
#print axioms ramsey125
#print axioms ramsey127
end Erdos556External.Odd62FirstInterpolation
