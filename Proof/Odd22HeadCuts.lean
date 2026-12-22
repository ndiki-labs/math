module
import all Odd22HeadNumbers
import all Erdos556External.SeparatorCreditActual
import all Odd62HeadCuts

/-! Apply the verified arithmetic to the actual partitions of the induced core. -/
namespace Erdos556External.Odd22HeadCuts
open Erdos556 RamseyC9 SimpleGraph Odd22Ramp Odd22HeadNumbers
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

structure Cut {N : Nat} (G : Graph N) (host : List (Fin N)) where
  removed : List (Fin N)
  left : List (Fin N)
  right : List (Fin N)
  few : removed.length<18
  cover : (left++removed++right).Perm host
  first : left≠[]
  last : right≠[]
  separated : ∀ x∈left,∀ y∈right,¬G.Adj x y

private theorem paid {N m : Nat} (G : Graph N) {core side : List (Fin N)}
    (once : side.Nodup) (inside : core.Sublist side)
    (bound : G.edgeCountIn side≤ceiling m side.length) :
    G.edgeCountIn side+credit m core.length side.length≤ceiling m side.length+G.edgeCountIn core := by
  unfold credit
  have smaller := EdgeDeficitBudget.edges_partition G core (List.Nodup.sublist inside once)
  have larger := EdgeDeficitBudget.edges_partition G side once
  have retained := EdgeDeficitBudget.sublist_edges (EdgeDeficitBudget.missing G) inside
  exact SeparatorCreditArithmetic.lift_credit bound (by omega)

def smallSideBase (m t a z : Nat) : Nat :=
  ceiling m (z+t)+t*a+Nat.choose a 2

theorem edge_budgets {m : Nat}
    (colour : Erdos556.EdgeColouring (8*m+1)) (sym : ∀ x y,colour x y=colour y x)
    (c : Fin 3)
    (K : Core m (colourGraph colour sym c))
    (Q : Cut (colourGraph colour sym c) K.vertices) :
    ¬(ceiling m (Q.left++Q.removed).length+ceiling m (Q.removed++Q.right).length≤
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
  have aBound := K.proper (A++S) (List.nodup_append.mp full).1 aSmall
  have bBound := K.proper R (List.nodup_append.mp reassoc).2.1 bSmall
  change G.edgeCountIn (A++S)≤ceiling m (A++S).length at aBound
  change G.edgeCountIn R≤ceiling m R.length at bBound
  have glued := SeparatorCreditActual.glued_two G A S B Q.separated
  rw [G.edgeCountIn_perm cover] at glued
  have strict := K.above
  change ceiling m K.vertices.length<G.edgeCountIn K.vertices at strict
  constructor
  · intro expected
    change ceiling m (A++S).length+ceiling m R.length≤ceiling m K.vertices.length+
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
    ceiling m (B.length+S.length)+S.length*A.length+Nat.choose A.length 2
  have rLength : R.length=B.length+S.length := by simp [R,Nat.add_comm]
  rw [rLength] at bBound
  rw [Nat.mul_comm A.length S.length] at rows
  omega

private instance (m s t a z : Nat) : Decidable (Paid m s t a z) := by
  unfold Paid
  infer_instance

private def smallRows (m : Nat) : Bool :=
  (List.range 3).all fun i =>
    let s := 4*m+1+i
    (List.range 2).all fun t =>
      (List.range s).all fun a =>
        let z := s-(a+t)
        decide (degreeAfter m s t+1≤a → a≤z → Paid m s t a z)

private theorem small_paid {m s t a z : Nat} (lo : 22≤m) (hi : m≤22)
    (later : 4*m+1≤s) (top : s≤4*m+3) (few : t≤1)
    (lower : degreeAfter m s t+1≤a) (sorted : a≤z) (mass : a+z+t=s) :
    Paid m s t a z := by
  have checked : smallRows m=true := by
    have exactM : m=22 := by omega
    subst m
    decide +kernel
  have row := List.all_eq_true.mp checked (s-(4*m+1)) (List.mem_range.mpr (by omega))
  rw [show 4*m+1+(s-(4*m+1))=s by omega] at row
  have col := List.all_eq_true.mp row t (List.mem_range.mpr (by omega))
  have item := List.all_eq_true.mp col a (List.mem_range.mpr (by omega))
  have missingSide : s-(a+t)=z := by omega
  have result : degreeAfter m s t+1≤a → a≤s-(a+t) → Paid m s t a (s-(a+t)) :=
    of_decide_eq_true item
  rw [missingSide] at result
  exact result lower sorted

private def smallStock (m : Nat) : Prop :=
  ∀ s : Fin (4*m+4), 4*m+1≤s.val → m+8≤minimumDegree m s.val

private theorem small_stock (m : Nat) (lo : 22≤m) (hi : m≤22) : smallStock m := by
  unfold smallStock
  have exactM : m=22 := by omega
  subst m
  decide +kernel

theorem degree_floor {m s : Nat} (lo : 22≤m) (hi : m≤22)
    (later : 4*m+1≤s) (top : s≤4*m+3) : m+8≤minimumDegree m s :=
  small_stock m lo hi ⟨s,by omega⟩ later

private theorem profiles {m : Nat} (lo : 22≤m) (hi : m≤22)
    (colour : Erdos556.EdgeColouring (8*m+1)) (sym : ∀ x y,colour x y=colour y x)
    (c : Fin 3) (K : Core m (colourGraph colour sym c))
    (later : 4*m+1≤K.vertices.length) (top : K.vertices.length≤4*m+3)
    (Q : Cut (colourGraph colour sym c) K.vertices) :
    2≤Q.removed.length ∧ shoreFloor m K.vertices.length Q.removed.length≤(Q.left++Q.removed).length ∧
      shoreFloor m K.vertices.length Q.removed.length≤(Q.right++Q.removed).length := by
  classical
  let G := colourGraph colour sym c
  let s := K.vertices.length
  let t := Q.removed.length
  let a := Q.left.length
  let z := Q.right.length
  have mass : a+z+t=s := by
    have h := Q.cover.length_eq
    simp only [List.length_append] at h
    omega
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil Q.left Q.first
  obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil Q.right Q.last
  have dx := K.minimum later x
    (Q.cover.subset (List.mem_append_left Q.right (List.mem_append_left Q.removed hx)))
  have dy := K.minimum later y (Q.cover.subset (List.mem_append_right (Q.left++Q.removed) hy))
  have sideA := ActualSeparatorBudget.side_order_of_actual_degree G K.vertices
    Q.left Q.removed Q.right Q.cover Q.separated x hx dx
  have rotate : (Q.right++Q.removed++Q.left).Perm (Q.left++(Q.right++Q.removed)) := List.perm_append_comm
  have swap : (Q.right++Q.removed).Perm (Q.removed++Q.right) := List.perm_append_comm
  have exchanged : (Q.right++Q.removed++Q.left).Perm (Q.left++Q.removed++Q.right) := by
    simpa only [List.append_assoc] using rotate.trans (swap.append_left Q.left)
  have sideB := ActualSeparatorBudget.side_order_of_actual_degree G K.vertices Q.right Q.removed Q.left
    (exchanged.trans Q.cover) (fun u hu v hv edge=>Q.separated v hv u hu (G.symmetric edge)) y hy dy
  change minimumDegree m s+1≤a+t at sideA
  change minimumDegree m s+1≤z+t at sideB
  have floor : m+8≤minimumDegree m s := degree_floor lo hi later top
  have few : t<18 := Q.few
  have aLower : degreeAfter m s t+1≤a := by unfold degreeAfter; omega
  have zLower : degreeAfter m s t+1≤z := by unfold degreeAfter; omega
  have unPaid : ¬Paid m s t a z := by
    have unpaid := (edge_budgets colour sym c K Q).1
    simpa only [Paid,s,t,a,z,List.length_append,Nat.add_comm t z] using unpaid
  have symmPay : Paid m s t z a ↔ Paid m s t a z := by
    unfold Paid
    rw [Nat.add_comm (ceiling m (z+t)),Nat.max_comm (credit m t (z+t))]
  have both : shoreFloor m s t≤a+t ∧ shoreFloor m s t≤z+t := by
    rcases le_total a z with h|h
    · have rest := (covers lo hi later top few aLower h mass).resolve_left unPaid
      exact ⟨rest.1,rest.2.1⟩
    have rest := (covers lo hi later top few zLower h (by omega)).resolve_left (fun p=>unPaid (symmPay.mp p))
    exact ⟨rest.2.1,rest.1⟩
  have two : 2≤t := by
    by_contra! small
    rcases le_total a z with h|h
    · exact unPaid (small_paid lo hi later top (by omega) aLower h mass)
    exact unPaid (symmPay.mp (small_paid lo hi later top (by omega) zLower h (by omega)))
  simpa only [List.length_append] using And.intro two both

theorem surviving_sides {m : Nat} (lo : 22≤m) (hi : m≤22)
    (colour : Erdos556.EdgeColouring (8*m+1)) (sym : ∀ x y,colour x y=colour y x)
    (c : Fin 3) (K : Core m (colourGraph colour sym c))
    (later : 4*m+1≤K.vertices.length) (top : K.vertices.length≤4*m+3)
    (Q : Cut (colourGraph colour sym c) K.vertices) :
    shoreFloor m K.vertices.length Q.removed.length≤(Q.left++Q.removed).length ∧ shoreFloor m K.vertices.length Q.removed.length≤(Q.right++Q.removed).length :=
  (profiles lo hi colour sym c K later top Q).2

theorem connected_after_small_cut {m : Nat} (lo : 22≤m) (hi : m≤22)
    (colour : Erdos556.EdgeColouring (8*m+1)) (sym : ∀ x y,colour x y=colour y x)
    (c : Fin 3) (K : Core m (colourGraph colour sym c))
    (later : 4*m+1≤K.vertices.length) (top : K.vertices.length≤4*m+3) :
    ∀ D : Set {v : Fin (8*m+1) // v∈K.vertices}, D.ncard<2 →
      (((InitialCoreConnectivity.actualGraph (colourGraph colour sym c)).induce
        {v | v∈K.vertices}).induce Dᶜ).Connected := by
  apply InitialCoreConnectivity.connectedAfterDeletion_onFamily
    (InitialCoreConnectivity.actualGraph (colourGraph colour sym c)) K.vertices K.distinct (by omega)
  intro S A B few cover first last separated
  let Q : Cut (colourGraph colour sym c) K.vertices := ⟨S,A,B,by omega,cover,first,last,separated⟩
  have lower := (profiles lo hi colour sym c K later top Q).1
  exact (not_le_of_gt few) lower

#print axioms edge_budgets
#print axioms connected_after_small_cut
end Erdos556External.Odd22HeadCuts
