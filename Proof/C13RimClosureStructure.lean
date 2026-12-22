module
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import all C13StoppedRim

/-! Christian Hissibini, private. The degree-sum closure of the twelve-vertex
rim has universal vertices and a regular complement. A rim edge among the
remaining vertices joins equal closed neighbourhoods. -/
namespace Erdos556External.C13RimClosureStructure

open SimpleGraph
open scoped Classical BigOperators
set_option autoImplicit false

noncomputable def upper (G : SimpleGraph (Fin 12)) : Finset (Fin 12) :=
  Finset.univ.filter (fun v=>7≤G.degree v)

theorem upper_universal (G : SimpleGraph (Fin 12)) (minimum : ∀ v,6≤G.degree v)
    (closed : ∀ x y,x≠y → ¬G.Adj x y → G.degree x+G.degree y≤12)
    (v : Fin 12) (high : v∈upper G) (w : Fin 12) (ne : v≠w) : G.Adj v w := by
  classical
  by_contra missing
  have large := (Finset.mem_filter.mp high).2
  have other := minimum w
  have capped := closed v w ne missing
  omega

theorem lower_degree (G : SimpleGraph (Fin 12)) (minimum : ∀ v,6≤G.degree v)
    (v : Fin 12) (low : v∉upper G) : G.degree v=6 := by
  classical
  have max : ¬7≤G.degree v := fun h=>low (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  have floor := minimum v
  omega

theorem upper_size (G : SimpleGraph (Fin 12)) (minimum : ∀ v,6≤G.degree v)
    (closed : ∀ x y,x≠y → ¬G.Adj x y → G.degree x+G.degree y≤12)
    (incomplete : ¬∀ x y,x≠y → G.Adj x y) :
    (upper G).card=0 ∨ (upper G).card=2 ∨ (upper G).card=4 ∨ (upper G).card=6 := by
  classical
  let A := upper G
  have universal := upper_universal G minimum closed
  have pos : ∃ v : Fin 12,v∉A := by
    by_contra! every
    exact incomplete (fun u v ne=>universal u (every u) v ne)
  obtain ⟨v,low⟩ := pos
  have included : A⊆G.neighborFinset v := by
    intro w high
    exact (G.mem_neighborFinset v w).mpr
      (universal w high v (fun same=>low (same ▸ high))).symm
  have cap := Finset.card_le_card included
  rw [G.card_neighborFinset_eq_degree,lower_degree G minimum v low] at cap
  have complement (v : Fin 12) : Gᶜ.degree v=if v∈A then 0 else 5 := by
    by_cases high : v∈A
    · have zero : Gᶜ.neighborFinset v=∅ := by
        ext w
        simp only [Finset.notMem_empty,iff_false]
        intro member
        have edge := (Gᶜ.mem_neighborFinset v w).mp member
        exact edge.2 (universal v high w edge.1)
      rw [ite_eq_left high,←Gᶜ.card_neighborFinset_eq_degree,zero,Finset.card_empty]
    rw [ite_eq_right high,G.degree_compl,lower_degree G minimum v high]
    decide
  have sum := Gᶜ.sum_degrees_eq_twice_card_edges
  simp only [complement] at sum
  let B := (Finset.univ : Finset (Fin 12)) \ A
  have counted : (∑ v : Fin 12,if v∈A then 0 else 5)=5*B.card := by
    rw [show (fun v : Fin 12=>if v∈A then 0 else (5:Nat))=(fun v=>if v∈B then 5 else 0) from
      funext (fun v=>by by_cases high : v∈A <;> simp [B,high])]
    rw [←Finset.sum_filter]
    simp only [Finset.sum_const,Nat.nsmul_eq_mul]
    have same : (Finset.univ.filter (fun v=>v∈B))=B := by ext w; simp
    rw [same,Nat.mul_comm]
  rw [counted] at sum
  change A.card≤6 at cap
  have cardB : B.card=12-A.card := by
    unfold B
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
  have parity : A.card%2=0 := by omega
  change A.card=0 ∨ A.card=2 ∨ A.card=4 ∨ A.card=6
  omega

theorem closed_neighbours_match (G : SimpleGraph (Fin 12)) {u v : Fin 12}
    (edge : G.Adj u v) (du : G.degree u=6) (dv : G.degree v=6)
    (many : 5≤({w : Fin 12 | G.Adj u w ∧ G.Adj v w} : Set (Fin 12)).ncard) :
    insert u (G.neighborFinset u)=insert v (G.neighborFinset v) := by
  classical
  have near {a b z : Fin 12} (ab : G.Adj a b) (da : G.degree a=6)
      (enough : 5≤({w : Fin 12 | G.Adj a w ∧ G.Adj b w} : Set (Fin 12)).ncard)
      (az : G.Adj a z) (ne : z≠b) : G.Adj b z := by
    by_contra absent
    let C := ({w : Fin 12 | G.Adj a w ∧ G.Adj b w} : Set (Fin 12))
    have bFree : b∉C := fun h=>G.irrefl h.2
    have zFree : z∉insert b C := fun h=>h.elim ne (fun member=>absent member.2)
    have included : insert z (insert b C)⊆G.neighborSet a := by
      rintro w (same|same|member)
      · exact same.symm ▸ az
      · exact same.symm ▸ ab
      exact member.1
    have count := Set.ncard_le_ncard included
    rw [Set.ncard_insert_of_notMem zFree,Set.ncard_insert_of_notMem bFree] at count
    change 5≤C.ncard at enough
    change C.ncard+1+1≤Nat.card ↥(G.neighborSet a) at count
    rw [Nat.card_eq_fintype_card,G.card_neighborSet_eq_degree,da] at count
    omega
  have reversed : 5≤({w : Fin 12 | G.Adj v w ∧ G.Adj u w} : Set (Fin 12)).ncard := by
    simpa only [and_comm] using many
  ext w
  simp only [Finset.mem_insert,mem_neighborFinset]
  constructor
  · rintro (rfl|seen)
    · exact Or.inr edge.symm
    by_cases eq : w=v
    · exact Or.inl eq
    exact Or.inr (near edge du many seen eq)
  rintro (rfl|seen)
  · exact Or.inr edge
  by_cases eq : w=u
  · exact Or.inl eq
  exact Or.inr (near edge.symm dv reversed seen eq)

#print axioms upper_size
#print axioms closed_neighbours_match
end Erdos556External.C13RimClosureStructure
