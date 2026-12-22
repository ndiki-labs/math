module
import all Erdos556External.C6AttachmentCap
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Ring

/-! Christian Hissibini. The oriented two-edge paths of a graph without triangles
or quadrilaterals use distinct ordered nonedges. This is the second edge bound
for the exterior in the nine-vertex base. -/
namespace Erdos556External.C6WedgeBudget

open C6ShortCyclePaths SimpleGraph
open scoped BigOperators
set_option autoImplicit false
universe u

private abbrev DistinctPair (A : Type u) := {p : A × A // p.1 ≠ p.2}

private abbrev Wedge {V : Type u} (G : SimpleGraph V) :=
  Σ v : V, DistinctPair (G.neighborSet v)

private def endpoints {V : Type u} {G : SimpleGraph V} (no3 : ¬ HasCycle G 3)
    (w : Wedge G) : Gᶜ.Dart := by
  let x := w.2.val.1
  let y := w.2.val.2
  refine ⟨(x.val, y.val), (G.compl_adj _ _).2 ⟨?_, ?_⟩⟩
  · exact fun h => w.2.property (Subtype.ext h)
  · intro xy
    exact no3 ((c6PathFact% Erdos556External.C6ShortCyclePaths.triangle)
      x.property xy y.property.symm)

private theorem endpoints_injective {V : Type u} {G : SimpleGraph V}
    (no3 : ¬ HasCycle G 3) (no4 : ¬ HasCycle G 4) :
    Function.Injective (endpoints no3) := by
  rintro ⟨a, ⟨⟨⟨x, ax⟩, ⟨y, ay⟩⟩, xy⟩⟩ ⟨b, ⟨⟨⟨x', bx⟩, ⟨y', by'⟩⟩, _⟩⟩ same
  have hx : x = x' := congrArg (fun d : Gᶜ.Dart => d.fst) same
  have hy : y = y' := congrArg (fun d : Gᶜ.Dart => d.snd) same
  subst x'
  subst y'
  have hab : a = b := by
    by_contra unequal
    exact no4 ((c6PathFact% Erdos556External.C6ShortCyclePaths.quad)
      ax.symm ay by'.symm bx (fun h => xy (Subtype.ext h)) unequal)
  subst b
  rfl

private theorem pair_count (A : Type u) [Fintype A] :
    Nat.card (DistinctPair A) = Fintype.card A * (Fintype.card A - 1) := by
  classical
  let equip : DistinctPair A ≃ (completeGraph A).Dart :=
    { toFun := fun p => ⟨p.val, (top_adj _ _).2 p.property⟩
      invFun := fun d => ⟨d.toProd, (top_adj _ _).1 d.adj⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr equip, Nat.card_eq_fintype_card, dart_card_eq_sum_degrees]
  simp [Finset.sum_const, Nat.nsmul_eq_mul]

private theorem degree_bound (d : Nat) : 2 * d ≤ d * (d - 1) + 2 := by
  by_cases small : d ≤ 1
  · obtain rfl | rfl : d = 0 ∨ d = 1 := by omega
    all_goals decide
  let k := d - 2
  have succ : d = k + 2 := by dsimp only [k]; omega
  rw [succ, show (k + 2) - 1 = k + 1 by omega]
  have expanded : (k + 2) * (k + 1) + 2 = 2 * (k + 2) + k * (k + 1) := by ring
  omega

/-- The exterior of a centre in the nine-vertex argument inherits this edge budget. -/
theorem edge_cap {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (no3 : ¬ HasCycle G 3) (no4 : ¬ HasCycle G 4) :
    6 * G.edgeFinset.card ≤ Fintype.card V * (Fintype.card V + 1) := by
  classical
  let n := Fintype.card V
  let e := G.edgeFinset.card
  let w := Nat.card (Wedge G)
  have counted : w = ∑ v : V, G.degree v * (G.degree v - 1) := by
    dsimp only [w, Wedge]
    rw [Nat.card_sigma]
    apply Finset.sum_congr rfl
    intro v _
    rw [pair_count, G.card_neighborSet_eq_degree]
  have injective : w ≤ Fintype.card Gᶜ.Dart := by
    calc
      w ≤ Nat.card Gᶜ.Dart := Nat.card_le_card_of_injective (endpoints no3) (endpoints_injective no3 no4)
      _ = Fintype.card Gᶜ.Dart := Nat.card_eq_fintype_card
  have ordered : Fintype.card Gᶜ.Dart + 2 * e = n * (n - 1) := by
    calc
      _ = ∑ v : V, (Gᶜ.degree v + G.degree v) := by
        rw [Finset.sum_add_distrib, ← (Gᶜ).dart_card_eq_sum_degrees,
          G.sum_degrees_eq_twice_card_edges]
      _ = ∑ _v : V, (n - 1) := by
        apply Finset.sum_congr rfl
        intro v _
        rw [G.degree_compl v]
        have lt : G.degree v < n := G.degree_lt_card_verts v
        omega
      _ = _ := by simp [Finset.sum_const, Nat.nsmul_eq_mul, n]
  have summed : 4 * e ≤ w + n * 2 := by
    have h : (∑ v : V, 2 * G.degree v) ≤ ∑ v : V, (G.degree v * (G.degree v - 1) + 2) :=
      Finset.sum_le_sum (fun v _ => degree_bound (G.degree v))
    rw [← Finset.mul_sum, G.sum_degrees_eq_twice_card_edges, Finset.sum_add_distrib, ← counted,
      Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul] at h
    omega
  have bound : 6 * e ≤ n * (n - 1) + n * 2 := by omega
  change 6 * e ≤ n * (n + 1)
  by_cases zero : n = 0
  · simpa [zero] using bound
  · rwa [← Nat.mul_add, show n - 1 + 2 = n + 1 by omega] at bound

#check edge_cap
#print axioms edge_cap

end Erdos556External.C6WedgeBudget
