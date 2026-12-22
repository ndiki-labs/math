module
import all Erdos556External.C6NineVertexCap
import all Erdos556External.DominantColourDensity
import all Erdos556External.InitialCoreConnectivity

/-! Christian Hissibini. Consumer of the half-edge reduction on the actual
colour class of K₂₁. The reduction itself remains a named premise. -/
namespace Erdos556External.C6HalfSubgraph

open C6ShortCyclePaths Erdos556 InitialCoreConnectivity SimpleGraph
open scoped BigOperators
set_option autoImplicit false

/-- The specialization of Füredi–Naor–Verstraëte, Theorem 3.3, used for C₆.
Both graphs are on the same vertex type. The inequality retains at least half
of the edges, including for an odd number of edges. -/
def HalfSubgraph : Prop :=
  ∀ G : SimpleGraph (Fin 21), ¬ HasCycle G 6 →
    ∃ H : SimpleGraph (Fin 21), H ≤ G ∧ ¬ HasCycle H 3 ∧ ¬ HasCycle H 4 ∧
      Nat.card G.edgeSet ≤ 2 * Nat.card H.edgeSet

private theorem actual_edge_count {n : Nat} (R : RamseyC9.Graph n) :
    Nat.card (actualGraph R).edgeSet=R.edgeCount := by
  classical
  let G := actualGraph R
  let all := List.finRange n
  have degree (v : Fin n) : G.degree v = R.degreeIn all v := by
    rw [←G.card_neighborSet_eq_degree]
    have filtered := Fintype.card_of_subtype (p := fun w => R.Adj v w)
      (all.toFinset.filter (fun w => R.Adj v w)) (by intro w; simp [all])
    exact filtered.trans (List.nodup_finRange n).card_eq_countP
  have rows : (∑ v : Fin n,G.degree v)= (all.map (R.degreeIn all)).sum := by
    simp_rw [degree]
    rw [←List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]
  have original := R.degree_sum all
  rw [R.edgeCountIn_finRange] at original
  have graphCount := G.sum_degrees_eq_twice_card_edges
  rw [rows] at graphCount
  have exactCount : G.edgeFinset.card=R.edgeCount := by omega
  calc
    Nat.card G.edgeSet = G.edgeFinset.card := by rw [Nat.card_eq_fintype_card,card_edgeSet]
    _ = R.edgeCount := exactCount

private theorem majority (colour : EdgeColouring 21) (symm : ∀ x y, colour x y = colour y x) :
    ∃ c : Fin 3, 70 ≤ Nat.card (actualGraph (RamseyC9.colourGraph colour symm c)).edgeSet := by
  let R (c : Fin 3) := RamseyC9.colourGraph colour symm c
  have partition := DominantColourDensity.actual_edge_partition colour symm
  change 2*((R 0).edgeCount+(R 1).edgeCount+(R 2).edgeCount)=420 at partition
  have winner : ∃ c : Fin 3,70≤(R c).edgeCount := by
    by_cases first : 70≤(R 0).edgeCount
    · exact ⟨0,first⟩
    by_cases second : 70≤(R 1).edgeCount
    · exact ⟨1,second⟩
    exact ⟨2,by omega⟩
  obtain ⟨c,h⟩ := winner
  exact ⟨c,by rwa [actual_edge_count]⟩

/-- The exact C₆ colouring statement conditional on the outstanding reduction. -/
theorem ramseyProperty (half : HalfSubgraph) : RamseyProperty 6 (4 * 6 - 3) := by
  classical
  intro colour symmetric
  by_contra absent
  obtain ⟨c, dense⟩ := majority colour symmetric
  let G := actualGraph (RamseyC9.colourGraph colour symmetric c)
  have no6 : ¬ HasCycle G 6 := by
    rintro ⟨vertices, injective, adjacent⟩
    exact absent ⟨vertices, injective, c, fun i => (adjacent i).2⟩
  obtain ⟨H, sub, no3, no4, retained⟩ := half G no6
  have inherited : ¬ HasCycle H 6 := by
    rintro ⟨vertices, injective, adjacent⟩
    exact no6 ⟨vertices, injective, fun i => sub (adjacent i)⟩
  have cap := C6NineVertexCap.cap_9_21 H (by decide) (by decide) no3 no4 inherited
  have large : 70 ≤ Nat.card G.edgeSet := dense
  simp only [Nat.card_eq_fintype_card, card_edgeSet] at retained large
  rw [Fintype.card_fin] at cap
  omega

#check ramseyProperty
#print axioms ramseyProperty

end Erdos556External.C6HalfSubgraph
