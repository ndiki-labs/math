module
import all C12AnchorCutBudget
import all RamseyC12.Wedges

/-! Christian Hissibini, private. Mantel's edge bound on the actual
Boolean graph via disjoint neighbourhoods and the second moment. -/
namespace Erdos556External.ActualMantelCore

open RamseyC12 C12AnchorCutBudget
set_option autoImplicit false

private theorem degree_pair {n : Nat} (G : Graph n) (triangleFree : G.TriangleFree)
    (x y : Fin n) (edge : G.adj x y=true) : G.degree x+G.degree y≤n := by
  let A := (Finset.univ : Finset (Fin n)).filter (fun u=>G.adj x u=true)
  let B := (Finset.univ : Finset (Fin n)).filter (fun u=>G.adj y u=true)
  have separated : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro z left right
    have no := triangleFree x y z edge (Finset.mem_filter.mp right).2
    have yes := (G.symm z x).trans (Finset.mem_filter.mp left).2
    exact Bool.false_ne_true (no.symm.trans yes)
  have size := Finset.card_le_univ (A∪B)
  rw [Finset.card_union_of_disjoint separated,Fintype.card_fin] at size
  change hits G Finset.univ x+hits G Finset.univ y≤n at size
  rwa [whole,whole] at size

theorem edge_bound {n : Nat} (G : Graph n) (triangleFree : G.TriangleFree) :
    G.edgeCount≤n*n/4 := by
  let L := List.finRange n
  have next := pairSum_le L
    (fun u v=>if G.adj u v then G.degree u+G.degree v else 0)
    (fun u v=>n*(if G.adj u v then 1 else 0)) (by
      intro u _ v _
      cases h : G.adj u v
      · simp [h]
      simpa [h] using degree_pair G triangleFree u v h)
  rw [G.degree_weighted_edges,pairSum_mul,←G.edgeCountIn_pairSum,Graph.edgeCountIn_finRange] at next
  have z : (((List.finRange n).map fun u=>G.degree u*G.degree u).sum : Int)≤(n : Int)*G.edgeCount := by
    exact_mod_cast next
  have squares : (((List.finRange n).map fun u=>G.degree u*G.degree u).sum : Int) =
      sumSquares G.integerDegrees := by
    rw [cast_nat_sum]
    simp only [List.map_map,Function.comp_def,Int.natCast_mul,Graph.integerDegrees]
    have identity (xs : List (Fin n)) :
        (xs.map fun u=>(G.degree u : Int)*G.degree u).sum =
          sumSquares (xs.map fun u=>(G.degree u : Int)) := by
      induction xs with
      | nil => rfl
      | cons x xs ih => simp [sumSquares,ih]
    exact identity _
  rw [squares] at z
  have moment := integer_cauchy G.integerDegrees
  have room : G.integerDegrees.length=n := by simp [Graph.integerDegrees]
  rw [room,G.integerDegrees_sum] at moment
  have nonneg : (0:Int)≤n := Int.natCast_nonneg _
  have scaled := Int.mul_le_mul_of_nonneg_left z nonneg
  by_contra! excess
  have epos : (0:Int)<G.edgeCount := by exact_mod_cast (show 0<G.edgeCount by omega)
  have enough : n*n<4*G.edgeCount := by omega
  have exactSquare : (2*(G.edgeCount : Int))*(2*(G.edgeCount : Int))=
      (4*(G.edgeCount : Int))*(G.edgeCount : Int) := by
    calc
      _ = ((2*2)*(G.edgeCount : Int))*(G.edgeCount : Int) := by ac_rfl
      _ = _ := rfl
  rw [exactSquare] at moment
  have overall : (4*(G.edgeCount : Int))*(G.edgeCount : Int) ≤
      ((n : Int)*n)*(G.edgeCount : Int) :=
    (moment.trans scaled).trans_eq (Int.mul_assoc _ _ _).symm
  have endOfProof := Int.le_of_mul_le_mul_right overall epos
  exact (not_le_of_gt enough) (by exact_mod_cast endOfProof)

#print axioms edge_bound

end Erdos556External.ActualMantelCore
