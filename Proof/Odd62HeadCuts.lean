module
import all Odd62HeadCutCheck
import all Odd62FirstInterpolation
import all Erdos556External.AdaptiveCutCaps
import all Erdos556External.SeparatorCreditActual

/-! Reduce head connectivity to only the surviving actual list cuts. -/
namespace Erdos556External.Odd62HeadCuts

open SimpleGraph Erdos556 RamseyC9 Odd62Ramp
open Odd62LateCuts (exactCap)
open Odd62PostHeadCuts (credit)
open Odd62HeadCutCheck (survives)
set_option autoImplicit false

structure Cut {N : Nat} (G : Graph N) (host : List (Fin N)) where
  removed : List (Fin N)
  left : List (Fin N)
  right : List (Fin N)
  few : removed.length<32
  cover : (left++removed++right).Perm host
  first : left≠[]
  last : right≠[]
  separated : ∀ x∈left,∀ y∈right,¬G.Adj x y

abbrev Cut.profile {N : Nat} {G : Graph N} {host : List (Fin N)}
    (Q : Cut G host) (m : Nat) : Prop :=
  survives m host.length Q.removed.length (Q.left++Q.removed).length (Q.removed++Q.right).length

private theorem paid {N m : Nat} (G : Graph N) {core side : List (Fin N)}
    (once : side.Nodup) (inside : core.Sublist side)
    (bound : G.edgeCountIn side≤exactCap m side.length) :
    G.edgeCountIn side+credit m core.length side.length≤exactCap m side.length+G.edgeCountIn core := by
  unfold Odd62PostHeadCuts.credit
  have smaller := EdgeDeficitBudget.edges_partition G core (List.Nodup.sublist inside once)
  have larger := EdgeDeficitBudget.edges_partition G side once
  have retained := EdgeDeficitBudget.sublist_edges (EdgeDeficitBudget.missing G) inside
  exact SeparatorCreditArithmetic.lift_credit bound (by omega)

def smallSideBase (m t a z : Nat) : Nat :=
  exactCap m (z+t)+t*a+Nat.choose a 2

theorem edge_budgets {m : Nat} (lo : 62≤m)
    (colour : Erdos556.EdgeColouring (8*m+1)) (sym : ∀ x y,colour x y=colour y x)
    (c : Fin 3) (absence : ¬MonochromaticCycle (2*m+1) colour)
    (K : Core m (colourGraph colour sym c))
    (Q : Cut (colourGraph colour sym c) K.vertices) :
    ¬(exactCap m (Q.left++Q.removed).length+exactCap m (Q.removed++Q.right).length≤
      ceiling m K.vertices.length+max (credit m Q.removed.length (Q.left++Q.removed).length)
        (credit m Q.removed.length (Q.removed++Q.right).length)) ∧
    (Nat.choose Q.left.length 2-(colourGraph colour sym c).edgeCountIn Q.left)+
      ceiling m K.vertices.length+1≤smallSideBase m Q.removed.length Q.left.length Q.right.length := by
  classical
  let G := colourGraph colour sym c
  let S := Q.removed
  let A := Q.left
  let B := Q.right
  let R := S++B
  have cover : (A++S++B).Perm K.vertices := Q.cover
  have full := cover.nodup_iff.mpr K.distinct
  have reassoc : (A++R).Nodup := by simpa only [R,List.append_assoc] using full
  have mass := cover.length_eq
  have aPos : 0<A.length := List.length_pos_iff.mpr Q.first
  have bPos : 0<B.length := List.length_pos_iff.mpr Q.last
  simp only [List.length_append] at mass
  have aSmall : (A++S).length<K.vertices.length := by
    change 0<A.length at aPos
    change 0<B.length at bPos
    rw [List.length_append]
    omega
  have bSmall : R.length<K.vertices.length := by
    change 0<A.length at aPos
    rw [show R.length=S.length+B.length from List.length_append]
    omega
  have bound (xs : List (Fin (8*m+1))) (distinct : xs.Nodup) (proper : xs.length<K.vertices.length) :
      G.edgeCountIn xs≤exactCap m xs.length := by
    by_cases small : xs.length≤4*m
    · rw [exactCap,ite_eq_left small]
      exact AdaptiveCutCaps.actual_small_cap (by omega : 2≤m) colour sym c absence xs distinct small
    rw [exactCap,ite_eq_right small]
    exact K.proper xs distinct proper
  have aBound := bound (A++S) (List.nodup_append.mp full).1 aSmall
  have bBound := bound R (List.nodup_append.mp reassoc).2.1 bSmall
  have glued := SeparatorCreditActual.glued_two G A S B Q.separated
  rw [G.edgeCountIn_perm cover] at glued
  have strict := K.above
  change ceiling m K.vertices.length<G.edgeCountIn K.vertices at strict
  constructor
  · intro expected
    change exactCap m (A++S).length+exactCap m R.length≤ceiling m K.vertices.length+
      max (credit m S.length (A++S).length) (credit m S.length R.length) at expected
    have payA := paid (m:=m) G (List.nodup_append.mp full).1
      (List.sublist_append_right _ _) aBound
    have payB := paid (m:=m) G (List.nodup_append.mp reassoc).2.1
      (List.sublist_append_left S B) bBound
    change G.edgeCountIn (A++S)+credit m S.length (A++S).length≤_ at payA
    change G.edgeCountIn (S++B)+credit m S.length (S++B).length≤_ at payB
    dsimp only [R] at expected bBound payB
    rw [Nat.max_def] at expected
    split at expected <;> omega
  have enumeration : (A++R).Perm K.vertices := by
    simpa only [R,List.append_assoc] using cover
  have cross (x : Fin (8*m+1)) (hx : x∈A) : G.degreeIn R x≤S.length := by
    dsimp only [R]
    rw [G.degreeIn_append,CutEdgeBudget.degree_zero G B x (Q.separated x hx),Nat.add_zero]
    exact List.countP_le_length
  have rows := CutEdgeBudget.row_sum_le A (G.degreeIn R) S.length cross
  have count := G.edgeCountIn_append A R
  rw [G.edgeCountIn_perm enumeration] at count
  have complete := InitialHereditaryCore.complete_bound G A
  change (Nat.choose A.length 2-G.edgeCountIn A)+ceiling m K.vertices.length+1≤
    exactCap m (B.length+S.length)+S.length*A.length+Nat.choose A.length 2
  have rLength : R.length=B.length+S.length := by simp [R,Nat.add_comm]
  rw [rLength] at bBound
  rw [Nat.mul_comm A.length S.length] at rows
  omega

theorem surviving_profile {m : Nat} (lo : 62≤m) (hi : m≤63)
    (colour : Erdos556.EdgeColouring (8*m+1)) (sym : ∀ x y,colour x y=colour y x)
    (c : Fin 3) (absence : ¬MonochromaticCycle (2*m+1) colour)
    (K : Core m (colourGraph colour sym c)) (later : 4*m+2≤K.vertices.length)
    (top : K.vertices.length≤4*m+5)
    (Q : Cut (colourGraph colour sym c) K.vertices) : Q.profile m := by
  classical
  let G := colourGraph colour sym c
  let s := K.vertices.length
  let δ := (s+3)/4+surplus m s
  let S := Q.removed
  let A := Q.left
  let B := Q.right
  have few := Q.few
  have cover := Q.cover
  have first := Q.first
  have last := Q.last
  have separated := Q.separated
  change (A++S++B).Perm K.vertices at cover
  change ∀ x∈A,∀ y∈B,¬G.Adj x y at separated
  have degree (x : Fin (8*m+1)) (inCore : x∈K.vertices) :
      δ≤G.degreeIn K.vertices x := K.minimum later x inCore
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil A first
  obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil B last
  have dx := degree x (cover.subset (List.mem_append_left B (List.mem_append_left S hx)))
  have dy := degree y (cover.subset (List.mem_append_right (A++S) hy))
  have sideA := ActualSeparatorBudget.side_order_of_actual_degree G K.vertices A S B cover separated x hx dx
  have rotate : (B++S++A).Perm (A++(B++S)) := List.perm_append_comm
  have swap : (B++S).Perm (S++B) := List.perm_append_comm
  have exchanged : (B++S++A).Perm (A++S++B) := by
    simpa only [List.append_assoc] using rotate.trans (swap.append_left A)
  have sideB := ActualSeparatorBudget.side_order_of_actual_degree G K.vertices B S A
    (exchanged.trans cover) (fun u hu v hv edge=>separated v hv u hu (G.symmetric edge)) y hy dy
  have mass := cover.length_eq
  simp only [List.length_append] at mass
  have aPos := List.length_pos_of_mem hx
  have bPos := List.length_pos_of_mem hy
  have expected := Odd62HeadCutCheck.covers lo hi s S.length (A++S).length (S++B).length later top few
    (by simpa only [δ,List.length_append] using sideA)
    (by simpa only [δ,List.length_append,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using sideB)
    (by simp only [List.length_append];omega)
  exact expected.resolve_left (edge_budgets lo colour sym c absence K Q).1

def ExcludesSurvivingCuts (m : Nat) : Prop :=
  ∀ (colour : Erdos556.EdgeColouring (8*m+1)) (sym : ∀ x y,colour x y=colour y x)
    (c : Fin 3), ¬MonochromaticCycle (2*m+1) colour →
    ∀ K : Core m (colourGraph colour sym c),4*m+2≤K.vertices.length → K.vertices.length≤4*m+5 →
    ∀ Q : Cut (colourGraph colour sym c) K.vertices, Q.removed.length<30 → Q.profile m → False

theorem connectivity {m : Nat} (lo : 62≤m) (hi : m≤63)
    (exclude : ExcludesSurvivingCuts m) : Odd62FourOrders.HighSurplusConnectivity m := by
  intro colour sym c absence K later top
  apply InitialCoreConnectivity.connectedAfterDeletion_onFamily
    (InitialCoreConnectivity.actualGraph (colourGraph colour sym c)) K.vertices K.distinct (by omega)
  intro S A B few cover first last separated
  let Q : Cut (colourGraph colour sym c) K.vertices :=
    ⟨S,A,B,by omega,cover,first,last,separated⟩
  exact exclude colour sym c absence K later top Q few (surviving_profile lo hi colour sym c absence K later top Q)

theorem connected_after_small_cut {m : Nat} (lo : 62≤m) (hi : m≤63)
    (colour : Erdos556.EdgeColouring (8*m+1)) (sym : ∀ x y,colour x y=colour y x)
    (c : Fin 3) (absence : ¬MonochromaticCycle (2*m+1) colour)
    (K : Core m (colourGraph colour sym c)) (later : 4*m+2≤K.vertices.length)
    (top : K.vertices.length≤4*m+5) :
    ∀ D : Set {v : Fin (8*m+1) // v∈K.vertices},
      D.ncard<Odd62HeadCutCheck.minimumCutSize m K.vertices.length →
      (((InitialCoreConnectivity.actualGraph (colourGraph colour sym c)).induce
        {v | v∈K.vertices}).induce Dᶜ).Connected := by
  have short : Odd62HeadCutCheck.minimumCutSize m K.vertices.length≤29 := by
    unfold Odd62HeadCutCheck.minimumCutSize
    split_ifs <;> omega
  apply InitialCoreConnectivity.connectedAfterDeletion_onFamily
    (InitialCoreConnectivity.actualGraph (colourGraph colour sym c)) K.vertices K.distinct (by omega)
  intro S A B few cover first last separated
  let Q : Cut (colourGraph colour sym c) K.vertices :=
    ⟨S,A,B,by omega,cover,first,last,separated⟩
  have h := (surviving_profile lo hi colour sym c absence K later top Q).1
  exact (not_le_of_gt few) h

theorem ramsey125 (interpolation : Odd62FirstInterpolation.Interpolation 62)
    (head : ExcludesSurvivingCuts 62) : RamseyProperty 125 497 :=
  Odd62FirstInterpolation.ramsey125 interpolation (connectivity (by decide) (by decide) head)

theorem ramsey127 (interpolation : Odd62FirstInterpolation.Interpolation 63)
    (head : ExcludesSurvivingCuts 63) : RamseyProperty 127 505 :=
  Odd62FirstInterpolation.ramsey127 interpolation (connectivity (by decide) (by decide) head)

#print axioms surviving_profile
#print axioms connected_after_small_cut
#print axioms ramsey125
#print axioms ramsey127
end Erdos556External.Odd62HeadCuts
