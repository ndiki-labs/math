module
import all C13RimExterior
import all C13DoubleEleven
import all C13ActualGirth

/-! Christian Hissibini, private. The two-contact savings use an
actual stable set. The exterior graph stays on its original labels. -/
namespace Erdos556External.C13GirthElevenFirst

open RamseyC12 C12RimSplice C12RostaFrame C12RostaRed C13ShortestOddRim
open C12ShortCircumference (relation)
open C13BipartiteBlock (StableCap)
open C13RimExterior C13OddRimBudget
open scoped BigOperators
set_option autoImplicit false

def doubles {n : Nat} {G : Graph n} {r : Rim G 11} (E : Exterior G r) : Finset (Fin (n-11)) :=
  Finset.univ.filter (fun i=>2≤E.contact i)

theorem double_cap {n : Nat} (G : Graph n) (r : Rim G 11) (E : Exterior G r)
    (shorter : MissingShorterOdd G 11) (avoid : ¬G.ContainsCycle 13)
    (stable : StableCap (relation G) 20) : (doubles E).card≤20 := by
  have bound := stable ((doubles E).map E.label) (by
    intro u hu v hv edge
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hv
    have insideI : 2≤E.contact i := (Finset.mem_filter.mp hi).2
    have insideJ : 2≤E.contact j := (Finset.mem_filter.mp hj).2
    have anchored : (touches r (E.label i)).Nonempty := Finset.card_pos.mp (by
      change 0<E.contact i
      omega)
    have no := C13DoubleEleven.against_double_attachment G r shorter avoid _ _ (E.fresh i) (E.fresh j)
      anchored insideJ
    exact Bool.false_ne_true (no.symm.trans edge))
  rwa [Finset.card_map] at bound

theorem cut_cap {n : Nat} {G : Graph n} {r : Rim G 11} (E : Exterior G r)
    (shorter : MissingShorterOdd G 11) : (∑ i,E.contact i)≤n-11+(doubles E).card := by
  classical
  have one (i : Fin (n-11)) : E.contact i≤1+(if 2≤E.contact i then 1 else 0) := by
    have maximum := E.cap (by decide) (by decide) shorter i
    split_ifs <;> omega
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>one i)
  rw [Finset.sum_add_distrib,Finset.sum_const,Nat.nsmul_eq_mul,mul_one,Finset.card_univ,Fintype.card_fin,
    ←Finset.sum_filter,Finset.sum_const,Nat.nsmul_eq_mul,mul_one] at sum
  exact sum

private theorem triangle_free {n : Nat} {G : Graph n} {r : Rim G 11} (E : Exterior G r)
    (shorter : MissingShorterOdd G 11) : E.graph.TriangleFree :=
  triangle_free_of_no_three E.graph (E.missing shorter 3 (by decide) (by decide))

theorem excludes46 (G : Graph 46) (r : Rim G 11)
    (shorter : MissingShorterOdd G 11) (avoid : ¬G.ContainsCycle 13)
    (stable : StableCap (relation G) 20) (dense : 386≤G.edgeCount) : False := by
  obtain ⟨E,covered⟩ := exists_exterior G r (by decide) shorter
  have cap := cut_cap E shorter
  have double := double_cap G r E shorter avoid stable
  have outer := ActualMantelCore.edge_bound E.graph (triangle_free E shorter)
  change E.graph.edgeCount≤306 at outer
  change (∑ i,E.contact i)≤35+(doubles E).card at cap
  omega

theorem bipartite47_48 {n : Nat} (G : Graph n) (r : Rim G 11)
    (orders : n=47 ∨ n=48) (shorter : MissingShorterOdd G 11)
    (avoid : ¬G.ContainsCycle 13) (stable : StableCap (relation G) 20)
    (dense : manuscriptFloor n≤G.edgeCount) :
    ∃ E : Exterior G r,G.edgeCount≤11+(∑ i,E.contact i)+E.graph.edgeCount ∧
      E.graph.edgeCount≥322 ∧ (relation E.graph).Bipartite := by
  classical
  obtain ⟨E,covered⟩ := exists_exterior G r (by decide) shorter
  have cap := cut_cap E shorter
  have double := double_cap G r E shorter avoid stable
  have low : 322≤E.graph.edgeCount := by
    rcases orders with rfl | rfl
    · change 389≤G.edgeCount at dense
      change (∑ i,E.contact i)≤36+(doubles E).card at cap
      omega
    change 391≤G.edgeCount at dense
    change (∑ i,E.contact i)≤37+(doubles E).card at cap
    omega
  refine ⟨E,covered,low,?_⟩
  by_contra odd
  obtain ⟨g,basic,parity,⟨rim⟩,least⟩ := C13ActualGirth.actual_shortest_odd E.graph odd
  have eleven : 11≤g := by
    by_contra! small
    exact E.missing shorter g parity small (exactRim E.graph rim)
  have fits : g≤n-11 := by simpa using Fintype.card_le_of_injective rim.vertices rim.vertices.injective
  have pay := physical E.graph rim parity (by omega) least ((n-11-g)*(n-11-g)/4) fun H none=>
    ActualMantelCore.edge_bound H (triangle_free_of_no_three H (none 3 (by decide) (by omega)))
  have room : n-11-g≤26 := by omega
  have squares := Nat.div_le_div_right (c := 4) (Nat.mul_le_mul room room)
  change (n-11-g)*(n-11-g)/4≤169 at squares
  omega

set_option pp.fullNames true in
#check @excludes46
#print axioms excludes46
#print axioms bipartite47_48

end Erdos556External.C13GirthElevenFirst
