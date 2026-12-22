module
import all C13RimExterior
import all C13ActualGirth
import all C13BipartiteDefects

/-! Christian Hissibini, private. The exterior of a shortest
nine-cycle in the dense C13 block is bipartite at orders 44 to 48. -/
namespace Erdos556External.C13GirthNineExterior

open RamseyC12 C12RimSplice C12RostaFrame C13ShortestOddRim C13RimExterior
open C13OddRimBudget C13BipartiteDefects
open C12ShortCircumference (relation edge_count)
open C13BipartiteBlock (StableCap)
open scoped BigOperators
set_option autoImplicit false

def missingCap (n : Nat) : Nat :=
  if n=44 then 8 else if n=45 then 23 else if n=46 then 39 else if n=47 then 57 else 76

private theorem integers : ∀ n : Fin 49,44≤n.val →
    298+9+2*(n.val-9)≤manuscriptFloor n.val ∧
    (n.val-9)*(n.val-9)/4+9+2*(n.val-9)≤manuscriptFloor n.val+missingCap n.val := by
  decide +kernel

private theorem product_bound (a b : Nat) : a*b≤(a+b)*(a+b)/4 := by
  have ordered (x y : Nat) (h : x≤y) : 4*(x*y)≤(x+y)*(x+y) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm k x]
    omega
  have square : 4*(a*b)≤(a+b)*(a+b) := by
    by_cases h : a≤b
    · exact ordered a b h
    simpa only [Nat.add_comm b a,Nat.mul_comm b a] using ordered b a (by omega)
  exact (Nat.le_div_iff_mul_le (by decide : 0<4)).mpr (by rwa [Nat.mul_comm])

theorem recruit {n : Nat} (G : Graph n) (r : Rim G 9) (lo : 44≤n) (hi : n≤48)
    (shorter : MissingShorterOdd G 9) (stable : StableCap (relation G) 20)
    (dense : manuscriptFloor n≤G.edgeCount) :
    ∃ E : Exterior G r, ∃ part : Fin (n-9)→Bool,
      G.edgeCount≤9+(∑ i,E.contact i)+E.graph.edgeCount ∧
      (∀ i j,(relation E.graph).Adj i j→part i≠part j) ∧
      (∀ c : Bool,n-29≤(side part c).card ∧ (side part c).card≤20) ∧
      (side part false).card*(side part true).card≤E.graph.edgeCount+missingCap n := by
  classical
  obtain ⟨E,edges⟩ := exists_exterior G r (by decide) shorter
  have each (i : Fin (n-9)) : E.contact i≤2 := E.cap (by decide) (by decide) shorter i
  have cut := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>each i)
  rw [Finset.sum_const,Nat.nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,Nat.mul_comm] at cut
  have bounds := integers ⟨n,by omega⟩ lo
  change 298+9+2*(n-9)≤manuscriptFloor n ∧
    (n-9)*(n-9)/4+9+2*(n-9)≤manuscriptFloor n+missingCap n at bounds
  have outerDense : 298≤E.graph.edgeCount := by omega
  have bipartite : (relation E.graph).Bipartite := by
    by_contra odd
    obtain ⟨k,lower,parity,⟨R⟩,least⟩ := C13ActualGirth.actual_shortest_odd E.graph odd
    have nine : 9≤k := by
      by_contra! small
      exact E.missing shorter k parity small (exactRim E.graph R)
    have fits : k≤n-9 := by simpa using Fintype.card_le_of_injective R.vertices R.vertices.injective
    have payment := physical E.graph R parity (by omega) least (((n-9)-k)*((n-9)-k)/4)
      (fun H avoid=>ActualMantelCore.edge_bound H
        (triangle_free_of_no_three H (avoid 3 (by decide) (by omega))))
    have room : n-9-k≤30 := by omega
    have square := Nat.div_le_div_right (c:=4) (Nat.mul_le_mul room room)
    change (n-9-k)*(n-9-k)/4≤225 at square
    omega
  obtain ⟨part,proper⟩ := bipartite
  have cap (c : Bool) : (side part c).card≤20 :=
    E.stable_cap stable _ (independent (relation E.graph) part proper c)
  refine ⟨E,part,edges,proper,?_,?_⟩
  · intro c
    have total := size_sum part c
    have c1 := cap c
    have c2 := cap (!c)
    exact ⟨by omega,c1⟩
  have balance := size_sum part false
  have maximum := product_bound (side part false).card (side part true).card
  change (side part false).card+(side part true).card=n-9 at balance
  rw [balance] at maximum
  omega

set_option pp.fullNames true in
#check @recruit
#print axioms recruit

end Erdos556External.C13GirthNineExterior
