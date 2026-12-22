module
import all Erdos556External.CutEdgeBudget

/-! Private candidate, Christian Hissibini. NOT YET KERNEL CHECKED.
r85 IMPAIRS-BLOC1-RAMPE-ET-NOYAUX.md, actual cut of the minimal ramp
graph. These identities concern the actual graph and actual list supports.
The arithmetic exclusion of every separator of size at most80 and the
connectivity/Menger interface remain separate necessary obligations.
-/
namespace Erdos556External.ActualSeparatorBudget
open RamseyC9
set_option autoImplicit false

/-- A separator counts its own edges twice on the right. There is no
missing cross-edge term when the actual two outside parts are anticomplete. -/
theorem actual_edge_budget {N : Nat} (G : Graph N) (A S B : List (Fin N))
    (noCross : ∀x∈A,∀y∈B,¬G.Adj x y) :
    G.edgeCountIn (A++S++B)≤G.edgeCountIn (A++S)+G.edgeCountIn (S++B) := by
  have cross : (A.map (G.degreeIn (S++B))).sum=(A.map (G.degreeIn S)).sum := by
    congr 1
    apply List.map_congr_left
    intro x hx
    rw [G.degreeIn_append,CutEdgeBudget.degree_zero G B x (noCross x hx),Nat.add_zero]
  have total := G.edgeCountIn_append A (S++B)
  rw [cross] at total
  have side := G.edgeCountIn_append A S
  have equal : G.edgeCountIn (A++S++B)=
      G.edgeCountIn A+G.edgeCountIn (S++B)+(A.map (G.degreeIn S)).sum := by
    simpa only [List.append_assoc] using total
  omega

/-- Actual covering of the host list transports the edge budget without
replacing the graph by an arbitrarily restricted witness view. -/
theorem host_edge_budget {N : Nat} (G : Graph N) (host A S B : List (Fin N))
    (cover : (A++S++B).Perm host) (noCross : ∀x∈A,∀y∈B,¬G.Adj x y) :
    G.edgeCountIn host≤G.edgeCountIn (A++S)+G.edgeCountIn (S++B) := by
  have bound := actual_edge_budget G A S B noCross
  rw [G.edgeCountIn_perm cover] at bound
  exact bound

/-- A vertex of the actual outside part has all its neighbours in A∪S.
This discharges the side-size estimate from the real minimum degree. -/
theorem side_order_of_actual_degree {N δ : Nat} (G : Graph N)
    (host A S B : List (Fin N)) (cover : (A++S++B).Perm host)
    (noCross : ∀x∈A,∀y∈B,¬G.Adj x y) (x : Fin N) (member : x∈A)
    (minimum : δ≤G.degreeIn host x) : δ+1≤A.length+S.length := by
  classical
  have counted := cover.countP_eq (fun y => decide (G.Adj x y))
  change G.degreeIn (A++S++B) x=G.degreeIn host x at counted
  rw [G.degreeIn_append,CutEdgeBudget.degree_zero G B x (noCross x member),Nat.add_zero] at counted
  have hx : x∈A++S := List.mem_append_left S member
  have upper := G.degreeIn_le_pred_length hx
  have positive : 1≤(A++S).length := by
    exact List.length_pos_iff.mpr (List.ne_nil_of_mem hx)
  simp only [List.length_append] at upper positive
  omega

#print axioms Erdos556External.ActualSeparatorBudget.host_edge_budget
#print axioms Erdos556External.ActualSeparatorBudget.side_order_of_actual_degree
end Erdos556External.ActualSeparatorBudget
