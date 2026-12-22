module
import all Erdos556External.EvenFourCycleCounts116
import all Erdos556External.EvenTriangleRamp116

/-! Christian Hissibini. Combine the two actual counts with the
bipartite bound for each edge. This reduction keeps the latter bound
as its exact outstanding graph premise. -/
namespace Erdos556External.EvenFourCycleInequality116

open SimpleGraph EvenEdgeNeighbourhoods116 EvenFourCycleCounts116 EvenTriangleRamp116
open scoped BigOperators Classical
set_option autoImplicit false
universe u

def excess (c d : ℚ) : ℚ := max 0 (2*c+1-d)

/-- The envelope of the three GRS ranges on the actual neighbourhood cuts. -/
def LocalBound {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℚ) : Prop :=
  ∀ edge : G.Dart,
    (Nat.card ((cut G edge.fst edge.snd).edgeSet) : ℚ) ≤
      c*((G.degree edge.fst : ℚ)-1+excess c (G.degree edge.fst)+
         ((G.degree edge.snd : ℚ)-1+excess c (G.degree edge.snd))-2*c)

private theorem pair_cast (V : Type u) [Fintype V] :
    (Nat.card (DistinctPair V) : ℚ) = (Fintype.card V : ℚ)*((Fintype.card V : ℚ)-1) := by
  rw [distinct_card]
  by_cases empty : Fintype.card V=0
  · simp [empty]
  · rw [Nat.cast_mul,Nat.cast_sub (by omega : 1≤Fintype.card V)]
    norm_num

private theorem square_lower (c d : ℚ) (nonneg : 0≤c) :
    linear c*d-loss c ≤ (4*c/3-c)*(d*(d-1)/2)-c/2*d*excess c d := by
  unfold excess
  by_cases small : d≤2*c+1
  · rw [max_eq_right (by linarith : 0≤2*c+1-d)]
    have equal : (4*c/3-c)*(d*(d-1)/2)-c/2*d*(2*c+1-d)-linear c*d+loss c =
        2*c/3*(d-3/2*(c+1/2))^2 := by
      unfold linear loss
      ring
    have positive : 0≤2*c/3*(d-3/2*(c+1/2))^2 := by positivity
    linarith
  · rw [max_eq_left (by linarith : 2*c+1-d≤0)]
    have equal : (4*c/3-c)*(d*(d-1)/2)-c/2*d*0-linear c*d+loss c =
        c/6*(d-3*(c+1/2))^2 := by
      unfold linear loss
      ring
    have positive : 0≤c/6*(d-3*(c+1/2))^2 := by positivity
    linarith

/-- The summed inequality for the actual triangle-free graph.
No conclusion about a graph with a supplied triangle or a small cut is used. -/
theorem edge_coefficient {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (absent : NoTriangle G) (c : ℚ) (nonneg : 0≤c) (localBound : LocalBound G c) :
    coefficient c*G.edgeFinset.card ≤
      variance c*((Fintype.card V : ℚ)*((Fintype.card V : ℚ)-1)/2)+loss c*Fintype.card V := by
  classical
  let d (v : V) : ℚ := G.degree v
  let j (o : Opposite G) : ℚ := Fintype.card (Common o)
  let n : ℚ := Fintype.card V
  let e : ℚ := G.edgeFinset.card
  let r : ℚ := 4*c/3
  let T : ℚ := variance c
  let S : ℚ := ∑ v : V, d v*(d v-1)
  let L : ℚ := ∑ v : V, d v*excess c (d v)
  let Q : ℚ := ∑ edge : G.Dart, (Nat.card ((cut G edge.fst edge.snd).edgeSet) : ℚ)
  have dsum : (∑ v : V,d v) = 2*e := by
    dsimp only [d,e]
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have dartsN : Fintype.card G.Dart = 2*G.edgeFinset.card := G.dart_card_eq_twice_card_edges
  have dartsQ : (Fintype.card G.Dart : ℚ) = 2*e := by
    dsimp only [e]
    exact_mod_cast dartsN
  have opposites : (Fintype.card (Opposite G) : ℚ) = n*(n-1)-2*e := by
    have total : ((Fintype.card V*(Fintype.card V-1) : Nat) : ℚ) = n*(n-1) := by
      rw [← distinct_card]
      exact pair_cast V
    have count' : 2*e+(Fintype.card (Opposite G) : ℚ) = n*(n-1) := by
      have converted := congrArg (fun v : Nat => (v : ℚ)) (opposite_count G)
      calc
        _ = ((2*G.edgeFinset.card+Nat.card (Opposite G) : Nat) : ℚ) := by
          simp [e,Nat.card_eq_fintype_card]
        _ = _ := converted.trans total
    linarith
  have wedge : (∑ o : Opposite G,j o) = S := by
    have eq := congrArg (fun v : Nat => (v : ℚ)) (wedge_count (G := G) absent)
    simp only [Nat.cast_sum] at eq
    calc
      _ = ∑ o : Opposite G,(Nat.card (Common o) : ℚ) := by
        simp only [j,Nat.card_eq_fintype_card]
      _ = ∑ v : V,(Nat.card (DistinctPair (G.neighborSet v)) : ℚ) := eq
      _ = _ := by simp only [pair_cast,card_neighborSet_eq_degree,S,d]
  have four : Q = ∑ o : Opposite G,j o*(j o-1) := by
    have eq := congrArg (fun v : Nat => (v : ℚ)) (four_count (G := G) absent)
    simp only [Nat.cast_sum,pair_cast] at eq
    exact eq
  have lower : 2*r*S-2*T*(n*(n-1)-2*e) ≤ Q := by
    rw [four,← wedge,← opposites]
    have point (o : Opposite G) : 2*r*j o-2*T ≤ j o*(j o-1) := by
      have equal : j o*(j o-1)-(2*r*j o-2*T) = (j o-(r+1/2))^2 := by
        dsimp only [T,r,variance]
        ring
      linarith only [equal,sq_nonneg (j o-(r+1/2))]
    have summed := Finset.sum_le_sum (fun o (_ : o ∈ (Finset.univ : Finset (Opposite G))) => point o)
    simpa only [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
      nsmul_eq_mul,mul_comm (Fintype.card (Opposite G) : ℚ),mul_assoc] using summed
  have upper : Q ≤ 2*c*(S+L)-4*c^2*e := by
    let weight (v : V) := d v-1+excess c (d v)
    have weighted : (∑ v : V,d v*weight v) = S+L := by
      simp only [weight,mul_add,Finset.sum_add_distrib,S,L]
    have vertexEnds : (∑ edge : G.Dart,(weight edge.fst+weight edge.snd)) = 2*(S+L) :=
      (endpoint_weights G weight).trans (congrArg (fun a : ℚ => 2*a) weighted)
    have reindex :
        (∑ edge : G.Dart,c*(weight edge.fst+weight edge.snd-2*c)) = 2*c*(S+L)-4*c^2*e := by
      rw [← Finset.mul_sum,Finset.sum_sub_distrib,vertexEnds,Finset.sum_const,Finset.card_univ,
        nsmul_eq_mul,dartsQ]
      ring
    rw [← reindex]
    apply Finset.sum_le_sum
    intro edge _
    exact localBound edge
  have combined : (r-c)/2*S-c/2*L+(T+c^2)*e ≤ T*(n*(n-1)/2) := by
    linarith only [lower,upper]
  have distribution : linear c*(2*e)-loss c*n ≤ (r-c)/2*S-c/2*L := by
    have point (v : V) : linear c*d v-loss c ≤
        (r-c)/2*(d v*(d v-1))-c/2*(d v*excess c (d v)) := by
      calc
        _ ≤ (r-c)*(d v*(d v-1)/2)-c/2*d v*excess c (d v) := square_lower c (d v) nonneg
        _ = _ := by ring
    have summed := Finset.sum_le_sum (fun v (_ : v ∈ (Finset.univ : Finset V)) => point v)
    rw [mul_comm (loss c) n]
    simpa only [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
      nsmul_eq_mul,dsum,S,L,n] using summed
  change coefficient c*e ≤ T*(n*(n-1)/2)+loss c*n
  unfold coefficient
  change (2*linear c+T+c^2)*e ≤ _
  linarith only [combined,distribution]

#check edge_coefficient
#print axioms edge_coefficient

end Erdos556External.EvenFourCycleInequality116
