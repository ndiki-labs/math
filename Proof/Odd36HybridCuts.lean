module
import all Odd36LateRows
import all TeamC73HybridPaid

/-! Private Erdős #556 collaboration under Christian Hissibini.
The three mixed deficit certificates are applied to actual shores. -/
namespace Erdos556External.Odd36HybridCuts

open RamseyC9 Odd36Ramp Odd36LateRows
open Even47Numerics (pairs)
set_option autoImplicit false
set_option maxRecDepth 16384

private theorem left_bound {n : Nat} (G : Graph n) (A S B : List (Fin n))
    (once : (A++S++B).Nodup) (noCross : ∀ x∈A,∀ y∈B,¬G.Adj x y)
    {s d : Nat} (degree : ∀ x∈A++S++B,d≤G.degreeIn (A++S++B) x)
    (right : G.edgeCountIn (S++B)≤ceiling 36 (S++B).length)
    (avoid : ¬ExteriorBlockReduction.ContainsExact G 73)
    (rule : AtHybrid s d S.length (A++S).length (S++B).length) :
    G.edgeCountIn (A++S++B)≤ceiling 36 s := by
  obtain ⟨eqD,ordersS,ordersB,caseA⟩ := rule
  subst d
  have stock (x : Fin n) (hx : x∈A) : 53≤G.degreeIn (A++S++B) x :=
    degree x (List.mem_append_left _ (List.mem_append_left _ hx))
  have rightExact : G.edgeCountIn (S++B)≤5112 := by
    rw [ordersB,show ceiling 36 143=5112 by decide +kernel] at right
    exact right
  rcases caseA with ⟨rfl,side⟩|⟨rfl,side⟩|⟨rfl,side⟩
  · have sizeA : A.length=49 := by rw [List.length_append] at side; omega
    have test : TeamC73HybridPaid.check A.length 24 S.length (53-S.length) 68=true := by
      rw [sizeA,ordersS]
      exact TeamC73HybridPaid.first_case
    have cut := TeamC73HybridPaid.bound G A S B once noCross stock test rightExact
      (by rwa [sizeA,show 49+24=73 by decide])
    rw [side,ordersS] at cut
    exact cut.trans (by decide +kernel)
  · have sizeA : A.length=50 := by rw [List.length_append] at side; omega
    have test : TeamC73HybridPaid.check A.length 23 S.length (53-S.length) 90=true := by
      rw [sizeA,ordersS]
      exact TeamC73HybridPaid.second_case
    have cut := TeamC73HybridPaid.bound G A S B once noCross stock test rightExact
      (by rwa [sizeA,show 50+23=73 by decide])
    rw [side,ordersS] at cut
    exact cut.trans (by decide +kernel)
  have sizeA : A.length=51 := by rw [List.length_append] at side; omega
  have test : TeamC73HybridPaid.check A.length 22 S.length (53-S.length) 113=true := by
    rw [sizeA,ordersS]
    exact TeamC73HybridPaid.third_case
  have cut := TeamC73HybridPaid.bound G A S B once noCross stock test rightExact
    (by rwa [sizeA,show 51+22=73 by decide])
  rw [side,ordersS] at cut
  exact cut.trans (by decide +kernel)

theorem actual {n : Nat} (G : Graph n) (A S B : List (Fin n))
    (once : (A++S++B).Nodup) (noCross : ∀ x∈A,∀ y∈B,¬G.Adj x y)
    {s d : Nat} (degree : ∀ x∈A++S++B,d≤G.degreeIn (A++S++B) x)
    (left : G.edgeCountIn (A++S)≤ceiling 36 (A++S).length)
    (right : G.edgeCountIn (S++B)≤ceiling 36 (S++B).length)
    (avoid : ¬ExteriorBlockReduction.ContainsExact G 73)
    (rule : Paid 36 s d S.length (A++S).length (S++B).length) :
    G.edgeCountIn (A++S++B)≤ceiling 36 s := by
  rcases rule with old|hybrid|reverse
  · exact OddPaidCuts.actual G A S B once noCross degree left right avoid old
  · exact left_bound G A S B once noCross degree right avoid hybrid
  have swap : (B++S++A).Perm (A++S++B) := by
    have p : (B++S++A).Perm (A++(B++S)) := List.perm_append_comm
    have q : (B++S).Perm (S++B) := List.perm_append_comm
    simpa only [List.append_assoc] using p.trans (q.append_left A)
  have swappedDegree (x : Fin n) (hx : x∈B++S++A) : d≤G.degreeIn (B++S++A) x := by
    rw [show G.degreeIn (B++S++A) x=G.degreeIn (A++S++B) x from swap.countP_eq _]
    exact degree x (swap.subset hx)
  have swappedRight : G.edgeCountIn (S++A)≤ceiling 36 (S++A).length := by
    rw [G.edgeCountIn_perm List.perm_append_comm,List.length_append,Nat.add_comm,←List.length_append]
    exact left
  have swappedRule : AtHybrid s d S.length (B++S).length (S++A).length :=
    by simpa only [List.length_append,Nat.add_comm] using reverse
  have cut := left_bound G B S A (swap.nodup_iff.mpr once)
    (fun x hx y hy edge=>noCross y hy x hx (G.symmetric edge)) swappedDegree swappedRight avoid swappedRule
  rwa [G.edgeCountIn_perm swap] at cut

#print axioms actual
end Erdos556External.Odd36HybridCuts
