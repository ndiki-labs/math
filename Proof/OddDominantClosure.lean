module
import all Erdos556External.HamiltonConnectedClosure

namespace Erdos556External.OddDominantClosure
open SimpleGraph HamiltonConnectedOre HamiltonConnectedClosure
open scoped Classical
set_option autoImplicit false
universe u

theorem from_good_vertices {V : Type u} [Fintype V] (G : SimpleGraph V)
    (good : Finset V) (size : 15≤Fintype.card V) (many : Fintype.card V≤good.card+2)
    (minDegree : ∀ x,4≤G.degree x)
    (high : ∀ x∈good,Fintype.card V+2≤2*G.degree x) :
    ∃ room : 2≤Fintype.card V,∀ a b,a≠b →
      Nonempty (HamiltonOrder G a b room) ∧
        (a∈good → b∈good → ∃ z,G.Adj a z ∧ G.Adj b z) := by
  classical
  have room : 2≤Fintype.card V := by omega
  have admissible (H : SimpleGraph V) (inside : G≤H)
      (someMissing : ¬∀ u v : V,u≠v → H.Adj u v) :
      ∃ u v : V,u≠v ∧ ¬H.Adj u v ∧ Fintype.card V+1≤H.degree u+H.degree v := by
    have minH (x : V) : 4≤H.degree x := (minDegree x).trans (G.degree_le_of_le inside)
    by_cases clique : ∀ x∈good,∀ y∈good,x≠y → H.Adj x y
    swap
    · push Not at clique
      obtain ⟨x,hx,y,hy,different,missing⟩ := clique
      have xle : G.degree x≤H.degree x := G.degree_le_of_le inside
      have yle : G.degree y≤H.degree y := G.degree_le_of_le inside
      have xa := Nat.mul_le_mul_left 2 xle
      have ya := Nat.mul_le_mul_left 2 yle
      have gx := high x hx
      have gy := high y hy
      exact ⟨x,y,different,missing,by omega⟩
    by_cases joined : ∀ x∈good,∀ y : V,y∉good → H.Adj x y
    swap
    · push Not at joined
      obtain ⟨x,hx,y,hy,noEdge⟩ := joined
      have broad : good.erase x ⊆ H.neighborFinset x := by
        intro z hz
        have mem := Finset.mem_erase.mp hz
        exact (H.mem_neighborFinset x z).mpr (clique x hx z mem.2 mem.1.symm)
      have count := Finset.card_le_card broad
      rw [Finset.card_erase_of_mem hx,card_neighborFinset_eq_degree] at count
      have floor := minH y
      exact ⟨x,y,fun same=>hy (same ▸ hx),noEdge,by omega⟩
    push Not at someMissing
    obtain ⟨x,y,different,absent⟩ := someMissing
    have outsideX : x∉good := by
      intro hx
      by_cases hy : y∈good
      · exact absent (clique x hx y hy different)
      exact absent (joined x hx y hy)
    have outsideY : y∉good := fun hy=>absent (joined y hy x outsideX).symm
    have stock {v : V} (out : v∉good) : good.card≤H.degree v := by
      rw [←card_neighborFinset_eq_degree]
      exact Finset.card_le_card (fun z hz=>(H.mem_neighborFinset v z).mpr (joined z hz v out).symm)
    have gx := stock outsideX
    have gy := stock outsideY
    exact ⟨x,y,different,absent,by omega⟩
  refine ⟨room,fun a b different=>⟨prescribed G room a b different admissible,?_⟩⟩
  intro ha hb
  have aa := high a ha
  have bb := high b hb
  have bound : Fintype.card V<G.degree a+G.degree b := by omega
  rw [←G.card_neighborFinset_eq_degree,←G.card_neighborFinset_eq_degree] at bound
  obtain ⟨z,hz⟩ := Finset.inter_nonempty_of_card_lt_card_add_card
    (s := Finset.univ) (t := G.neighborFinset a) (u := G.neighborFinset b)
    (Finset.subset_univ _) (Finset.subset_univ _) (by rw [Finset.card_univ];exact bound)
  exact ⟨z,(G.mem_neighborFinset a z).mp (Finset.mem_inter.mp hz).1,
    (G.mem_neighborFinset b z).mp (Finset.mem_inter.mp hz).2⟩

#print axioms from_good_vertices
end Erdos556External.OddDominantClosure
