module
import all Erdos556External.WeakTails

/-! Private #556, Christian Hissibini.
In a minimum-weak order, a strong triangle of weak tails forces the three
distinct heads to be independent in the allowed graph. This proves the
triangle-free property used for the transition bound. Adjacent cut indices
are handled by the literal two-cut theorem; its strong-tail premise then
contradicts the weak original step. No matching property is postulated.
-/
namespace Erdos556External.WeakTailBound

open Erdos556 Erdos556Splices OptimalWitnessOrder WeakTails TriangleFreeBound
universe u

theorem no_independent_three {V : Type u} (edge : V → V → Prop)
    (symmetric : ∀ {x y},edge x y → edge y x) (vertices : List V)
    (cap : IndependenceBound edge vertices 2)
    (a b c : V) (ha : a ∈ vertices) (hb : b ∈ vertices) (hc : c ∈ vertices)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (noab : ¬ edge a b) (noac : ¬ edge a c) (nobc : ¬ edge b c) : False := by
  have subset : [a,b,c] ⊆ vertices := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have distinct : [a,b,c].Nodup := by simp [ab,ac,bc]
  have independent : ∀ x ∈ [a,b,c],∀ y ∈ [a,b,c],x ≠ y → ¬ edge x y := by
    intro x hx y hy different
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact False.elim (different rfl)
    · exact noab
    · exact noac
    · exact fun h => noab (symmetric h)
    · exact False.elim (different rfl)
    · exact nobc
    · exact fun h => noac (symmetric h)
    · exact fun h => nobc (symmetric h)
    · exact False.elim (different rfl)
  have count := cap [a,b,c] subset distinct independent
  simp at count

theorem distinct_heads {V : Type u} (order : List V) (distinct : order.Nodup)
    (i j : Nat) (hi : i+1 < order.length) (hj : j+1 < order.length) (different : i ≠ j) :
    order[i+1] ≠ order[j+1] := by
  intro equal
  have indices := distinct.eq_of_getElem_eq hi hj equal
  exact different (by omega)

theorem minimum_weak_bound {V : Type u} (edge strong : V → V → Prop)
    (edgeSymm : ∀ {x y},edge x y → edge y x)
    (strongSymm : ∀ {x y},strong x y → strong y x)
    (strongIrrefl : ∀ x,¬ strong x x)
    (strongAllowed : ∀ {x y},strong x y → edge x y)
    (family : List V) (first last : V) (order : List V)
    (good : Good edge family first last order)
    (minimal : ∀ other,Good edge family first last other →
      weakCount (weakOf strong) order ≤ weakCount (weakOf strong) other)
    (a : Nat) (allowedCap : IndependenceBound edge family 2)
    (strongCap : IndependenceBound strong family a) :
    weakCount (weakOf strong) order ≤ triangleBound a := by
  let bad := tails (weakOf strong) order
  let restricted := fun x y => x ∈ bad ∧ y ∈ bad ∧ strong x y
  have symmetric : ∀ {x y},restricted x y → restricted y x := by
    intro x y h
    exact ⟨h.2.1,h.1,strongSymm h.2.2⟩
  have distinctOrder := good.2.1.1
  have free : TriangleFree restricted := by
    intro x y z xy yz zx
    obtain ⟨i,hi,rfl,wi⟩ := mem_tails_index (weakOf strong) order x xy.1
    obtain ⟨j,hj,rfl,wj⟩ := mem_tails_index (weakOf strong) order y xy.2.1
    obtain ⟨k,hk,rfl,wk⟩ := mem_tails_index (weakOf strong) order z yz.2.1
    have ij : i ≠ j := by intro equal; subst j; exact strongIrrefl _ xy.2.2
    have jk : j ≠ k := by intro equal; subst k; exact strongIrrefl _ yz.2.2
    have ki : k ≠ i := by intro equal; subst i; exact strongIrrefl _ zx.2.2
    have noij := heads_nonadjacent edge strong edgeSymm strongSymm strongAllowed
      family first last order good minimal i j hi hj ij wi wj xy.2.2
    have nojk := heads_nonadjacent edge strong edgeSymm strongSymm strongAllowed
      family first last order good minimal j k hj hk jk wj wk yz.2.2
    have noki := heads_nonadjacent edge strong edgeSymm strongSymm strongAllowed
      family first last order good minimal k i hk hi ki wk wi zx.2.2
    exact no_independent_three edge edgeSymm family allowedCap order[i+1] order[j+1] order[k+1]
      (good.1.mem_iff.mp (List.getElem_mem hi)) (good.1.mem_iff.mp (List.getElem_mem hj))
      (good.1.mem_iff.mp (List.getElem_mem hk))
      (distinct_heads order distinctOrder i j hi hj ij)
      (distinct_heads order distinctOrder i k hi hk ki.symm)
      (distinct_heads order distinctOrder j k hj hk jk)
      noij (fun h => noki (edgeSymm h)) nojk
  have subset : bad ⊆ family := by
    intro x hx
    exact good.1.mem_iff.mp ((tails_sublist (weakOf strong) order).subset hx)
  have cap : IndependenceBound restricted bad a := by
    intro xs inBad distinct independent
    apply strongCap xs (fun x hx => subset (inBad hx)) distinct
    intro x hx y hy different adjacent
    exact independent x hx y hy different ⟨inBad hx,inBad hy,adjacent⟩
  have bound := triangle_free_bound restricted symmetric free bad
    ((tails_sublist (weakOf strong) order).nodup distinctOrder) a cap
  simpa only [bad,tails_count] using bound

theorem exists_bounded_order {V : Type u} (edge strong : V → V → Prop)
    (edgeSymm : ∀ {x y},edge x y → edge y x)
    (strongSymm : ∀ {x y},strong x y → strong y x)
    (strongIrrefl : ∀ x,¬ strong x x)
    (strongAllowed : ∀ {x y},strong x y → edge x y)
    (family : List V) (first last : V)
    (existsOrder : ∃ order,Good edge family first last order)
    (a : Nat) (allowedCap : IndependenceBound edge family 2)
    (strongCap : IndependenceBound strong family a) :
    ∃ order,Good edge family first last order ∧ weakCount (weakOf strong) order ≤ triangleBound a := by
  obtain ⟨order,good,minimal⟩ := minimum_weak_order edge (weakOf strong) family first last existsOrder
  exact ⟨order,good,minimum_weak_bound edge strong edgeSymm strongSymm strongIrrefl strongAllowed
    family first last order good minimal a allowedCap strongCap⟩

#check minimum_weak_bound
#print axioms minimum_weak_bound
#check exists_bounded_order
#print axioms exists_bounded_order

end Erdos556External.WeakTailBound
