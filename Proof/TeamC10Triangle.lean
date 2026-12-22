module
import all Erdos556External.Even47GraphCaps

/-! Christian Hissibini. Private. We reuse the two incidence identities in
EvenFourCycleInequality116 with c=3. The lower tangent on common neighbours
has slope 10. The second tangent is taken at degree 12. -/
namespace Erdos556External.TeamC10Triangle

open SimpleGraph EvenEdgeNeighbourhoods116 EvenFourCycleCounts116 Even47Numerics
open EvenFourCycleInequality116 (excess LocalBound)
open scoped BigOperators Classical
set_option autoImplicit false
universe u

private theorem pair_cast (V : Type u) [Fintype V] :
    (Nat.card (DistinctPair V) : ℚ) = (Fintype.card V : ℚ)*((Fintype.card V : ℚ)-1) := by
  rw [distinct_card]
  by_cases empty : Fintype.card V=0
  · simp [empty]
  · rw [Nat.cast_mul,Nat.cast_sub (by omega : 1≤Fintype.card V)]
    norm_num

private theorem square_lower (d : ℚ) :
    23*d-144 ≤ (5-3)*(d*(d-1)/2)-3/2*d*excess 3 d := by
  unfold excess
  rcases le_total d 7 with h|h
  · rw [max_eq_right (by linarith : 0≤2*(3:ℚ)+1-d)]
    nlinarith only [sq_nonneg (d-69/10)]
  rw [max_eq_left (by linarith : 2*(3:ℚ)+1-d≤0)]
  nlinarith only [sq_nonneg (d-12)]

private theorem coefficient_bound {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (absent : NoTriangle G) (localBound : LocalBound G 3) :
    (561:ℚ)*G.edgeFinset.card ≤
      121*((Fintype.card V : ℚ)*((Fintype.card V : ℚ)-1)/2)+1152*Fintype.card V := by
  classical
  let c : ℚ := 3
  let d (v : V) : ℚ := G.degree v
  let j (o : Opposite G) : ℚ := Fintype.card (Common o)
  let n : ℚ := Fintype.card V
  let e : ℚ := G.edgeFinset.card
  let r : ℚ := 5
  let T : ℚ := 121/8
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
        dsimp only [T,r]
        ring
      rw [←sub_nonneg,equal]
      exact sq_nonneg _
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
    dsimp only [r,c,T] at lower upper ⊢
    linarith only [lower,upper]
  have distribution : 23*(2*e)-144*n ≤ (r-c)/2*S-c/2*L := by
    have point (v : V) : 23*d v-144 ≤
        (r-c)/2*(d v*(d v-1))-c/2*(d v*excess c (d v)) := by
      calc
        _ ≤ (r-c)*(d v*(d v-1)/2)-c/2*d v*excess c (d v) := square_lower (d v)
        _ = _ := by ring
    have summed := Finset.sum_le_sum (fun v (_ : v ∈ (Finset.univ : Finset V)) => point v)
    rw [mul_comm (144) n]
    simpa only [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
      nsmul_eq_mul,dsum,S,L,n] using summed
  change 561*e ≤ 121*(n*(n-1)/2)+1152*n
  dsimp only [r,c,T] at combined distribution
  linarith only [combined,distribution]

def cap (s : Nat) := (121*pairs s+1152*s)/561

private theorem pairs_cast (s : Nat) : (pairs s : ℚ)=(s : ℚ)*((s : ℚ)-1)/2 := by
  by_cases zero : s=0
  · simp [pairs,zero]
  have twice := congrArg (fun n : Nat => (n : ℚ)) (InitialHereditaryCore.choose_twice s)
  push_cast [Nat.cast_sub (show 1≤s by omega)] at twice
  rw [Even47GraphCaps.pairs_eq_choose]
  linarith only [twice]


theorem triangle_bound {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : Nat} (index : k=5) (budget : EvenTriangleCutBudget.EvenPathBudget.{u} (k-2))
    (absent : NoTriangle G) (noCycle : ¬(ActualOddBase.labelled G).HasCycleLength (2*k)) :
    G.edgeFinset.card≤cap (Fintype.card V) := by
  subst k
  have bound := coefficient_bound G absent (EvenTriangleCutBudget.cut_bounds G absent 3 budget noCycle)
  rw [←pairs_cast] at bound
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 561)).mpr
  rw [Nat.mul_comm]
  exact_mod_cast bound

#print axioms triangle_bound
end Erdos556External.TeamC10Triangle
