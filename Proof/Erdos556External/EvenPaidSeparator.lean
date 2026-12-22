module
import all Erdos556External.EvenPaidNumerics
import all Erdos556External.SeparatorCreditActual

/-! Christian Hissibini, private candidate. Use the same actual cut in
both hereditary subgraphs. Missing edges in the cut cannot exceed the
missing edges in either of those subgraphs. -/
namespace Erdos556External.EvenPaidSeparator

open RamseyC9 Even47Numerics EvenPaidNumerics SeparatorCreditArithmetic
set_option autoImplicit false

private theorem pairs_eq_choose (s : Nat) : pairs s=Nat.choose s 2 := by
  unfold pairs
  have exactCount := InitialHereditaryCore.choose_twice s
  omega

private theorem one_side {N : Nat} (G : Graph N) {S side : List (Fin N)}
    (once : side.Nodup) (inside : S.Sublist side) {cap : Nat}
    (bound : G.edgeCountIn side≤cap) :
    G.edgeCountIn side+credit (pairs S.length) (pairs side.length) cap≤cap+G.edgeCountIn S := by
  have partSmall := EdgeDeficitBudget.edges_partition G S (List.Nodup.sublist inside once)
  have partLarge := EdgeDeficitBudget.edges_partition G side once
  have missing := EdgeDeficitBudget.sublist_edges (EdgeDeficitBudget.missing G) inside
  rw [pairs_eq_choose, pairs_eq_choose]
  exact lift_credit bound (by omega)

theorem bound {N : Nat} (G : Graph N) (A S B : List (Fin N))
    (once : (A++S++B).Nodup) (noCross : ∀ u∈A, ∀ v∈B, ¬G.Adj u v)
    (cap : Nat → Nat)
    (left : G.edgeCountIn (A++S)≤cap (A++S).length)
    (right : G.edgeCountIn (S++B)≤cap (S++B).length) :
    G.edgeCountIn (A++S++B)≤paidCut cap S.length (A++S).length (S++B).length := by
  have firstOnce := (List.nodup_append.mp once).1
  have joinedOnce : (A++(S++B)).Nodup := by simpa only [List.append_assoc] using once
  have lastOnce := (List.nodup_append.mp joinedOnce).2.1
  have first := one_side G firstOnce (List.sublist_append_right A S) left
  have last := one_side G lastOnce (List.sublist_append_left S B) right
  have joined := SeparatorCreditActual.glued_two G A S B noCross
  have leftPaid := two joined first right
  have rightPaid : G.edgeCountIn (A++S++B)+
      credit (pairs S.length) (pairs (S++B).length) (cap (S++B).length)≤
      cap (A++S).length+cap (S++B).length := by omega
  unfold paidCut
  have paid := Nat.max_le.mpr
    (show credit (pairs S.length) (pairs (A++S).length) (cap (A++S).length)≤
        cap (A++S).length+cap (S++B).length-G.edgeCountIn (A++S++B) ∧
      credit (pairs S.length) (pairs (S++B).length) (cap (S++B).length)≤
        cap (A++S).length+cap (S++B).length-G.edgeCountIn (A++S++B) from
      ⟨by omega, by omega⟩)
  omega

#print axioms bound

end Erdos556External.EvenPaidSeparator
