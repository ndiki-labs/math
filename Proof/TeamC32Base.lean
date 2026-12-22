module

import all TeamC32InsertBounds

/-! Private Erdős #556 collaboration under Christian Hissibini.
Close the odd Hamiltonian boundary from the order-33 contact profiles. -/
namespace Erdos556External.TeamC32Base

open RamseyC12 C12RostaFrame C12ShortCircumference
open RamseyC9 (cycleStep)
open TeamC32PairCount TeamC32Contacts TeamC32Insert TeamC32InsertBounds
open Finset
open scoped BigOperators
set_option autoImplicit false

private theorem exceptional_slots :
    (0:I)∈maximumIndependent ∧ (1:I)∈oppositeMax ∧
    (27:I)∈oppositeMax ∧ (28:I)∈maximumIndependent ∧
    (29:I)∉maximumIndependent ∧ (30:I)∉maximumIndependent ∧
    (30:I)∉oppositeMax := by decide

private theorem translate_add (i j d : I) : (i-d)+j=(i+j)-d := by
  rw [sub_eq_add_neg,sub_eq_add_neg,add_right_comm]

private theorem placed (G : Graph 33) (R : Rim G 31) (d u : I) (a b : Fin 33)
    {W : Rim G 33} (hw : ∀ k,W.vertices k=labels G R (index (u-d)) a b k)
    (k : Fin 33) (h : k.val<31) :
    W.vertices k=R.vertices (index ((u+1+(k.val:I))-d)) := by
  rw [hw,interior_label G R (u-d) a b k h,translate_add,translate_add]

private theorem gaps (G : Graph 33) (P : C13HamiltonianPredecessors.Two G)
    (avoid : ¬G.ContainsCycle 32) (d : I)
    (aShape : shift (contacts G P.retained P.first) d=maximumIndependent)
    (bShape : shift (contacts G P.retained P.second) d=oppositeMax)
    (i : I) (member : i∈nearGap) :
    rimDeg G P.retained ((i+1)-d)+rimDeg G P.retained ((i+2)-d) ≤32 := by
  let R := P.retained
  let a := P.first
  let b := P.second
  have translateA (x : I) : x∈maximumIndependent ↔ x-d∈contacts G R a := by
    rw [←aShape,shifted]
  have translateB (x : I) : x∈oppositeMax ↔ x-d∈contacts G R b := by
    rw [←bShape,shifted]
  have before : (0:I)-d∈contacts G R a := (translateA _).mp exceptional_slots.1
  have after : ((0:I)-d)+1∈contacts G R b := by
    rw [translate_add,zero_add]
    exact (translateB _).mp exceptional_slots.2.1
  obtain ⟨U,hu⟩ := with_slot G R P.different P.freshFirst P.freshSecond P.edge before after
  have before' : (27:I)-d∈contacts G R b := (translateB _).mp exceptional_slots.2.2.1
  have after' : ((27:I)-d)+1∈contacts G R a := by
    rw [translate_add,show (27:I)+1=28 by decide]
    exact (translateA _).mp exceptional_slots.2.2.2.1
  obtain ⟨V,hv⟩ := with_slot G R P.different.symm P.freshSecond P.freshFirst
    ((relation G).symmetric P.edge) before' after'
  have uAt34 := placed G R d 0 a b hu (27:Fin 33) (by decide)
  have uAt35 := placed G R d 0 a b hu (28:Fin 33) (by decide)
  have uAt36 := placed G R d 0 a b hu (29:Fin 33) (by decide)
  have vAt36 := placed G R d 27 b a hv (2:Fin 33) (by decide)
  have vAtZero := placed G R d 27 b a hv (3:Fin 33) (by decide)
  change U.vertices 27=R.vertices (index ((28:I)-d)) at uAt34
  change U.vertices 28=R.vertices (index ((29:I)-d)) at uAt35
  change U.vertices 29=R.vertices (index ((30:I)-d)) at uAt36
  change V.vertices 2=R.vertices (index ((30:I)-d)) at vAt36
  change V.vertices 3=R.vertices (index ((0:I)-d)) at vAtZero
  have uFirst : U.vertices 31=a := by
    rw [hu]
    exact ite_eq_right (by decide : ¬(31:Fin 33).val<31) |>.trans (ite_eq_left rfl)
  have uSecond : U.vertices 32=b := by
    rw [hu]
    exact ite_eq_right (by decide : ¬(32:Fin 33).val<31) |>.trans (ite_eq_right (by decide))
  have vSecond : V.vertices 32=a := by
    rw [hv]
    exact ite_eq_right (by decide : ¬(32:Fin 33).val<31) |>.trans (ite_eq_right (by decide))
  have absentA35 : ¬(relation G).Adj (R.vertices (index ((29:I)-d))) a :=
    fun e=>exceptional_slots.2.2.2.2.1 ((translateA 29).mpr (touches.mpr ((relation G).symmetric e)))
  have absentA36 : ¬(relation G).Adj (R.vertices (index ((30:I)-d))) a :=
    fun e=>exceptional_slots.2.2.2.2.2.1 ((translateA 30).mpr (touches.mpr ((relation G).symmetric e)))
  have absentB36 : ¬(relation G).Adj (R.vertices (index ((30:I)-d))) b :=
    fun e=>exceptional_slots.2.2.2.2.2.2 ((translateB 30).mpr (touches.mpr ((relation G).symmetric e)))
  simp only [nearGap,mem_insert,mem_singleton] at member
  rcases member with rfl|rfl|rfl
  · have p := (rim_degree G U avoid 28).2
    change (33≤deg G (U.vertices 27)+deg G (U.vertices 28) → _ ∧
      (relation G).Adj (U.vertices 28) (U.vertices 31)) at p
    rw [uAt34,uAt35,uFirst] at p
    change deg G (R.vertices (index ((28:I)-d)))+deg G (R.vertices (index ((29:I)-d)))≤32
    by_contra! h
    exact absentA35 (p h).2
  · have p := (rim_degree G U avoid 29).2
    change (33≤deg G (U.vertices 28)+deg G (U.vertices 29) → _ ∧
      (relation G).Adj (U.vertices 29) (U.vertices 32)) at p
    rw [uAt35,uAt36,uSecond] at p
    change deg G (R.vertices (index ((29:I)-d)))+deg G (R.vertices (index ((30:I)-d)))≤32
    by_contra! h
    exact absentB36 (p h).2
  have p := (rim_degree G V avoid 3).2
  change (33≤deg G (V.vertices 2)+deg G (V.vertices 3) →
    (relation G).Adj (V.vertices 2) (V.vertices 32) ∧ _) at p
  rw [vAt36,vAtZero,vSecond] at p
  change deg G (R.vertices (index ((30:I)-d)))+deg G (R.vertices (index ((0:I)-d)))≤32
  by_contra! h
  exact absentA36 (p h).1

private theorem high (G : Graph 33) (P : C13HamiltonianPredecessors.Two G)
    (best : TeamC32Swap.Maximal G P) (avoid : ¬G.ContainsCycle 32) (d : I)
    (aShape : shift (contacts G P.retained P.first) d=maximumIndependent)
    (bShape : shift (contacts G P.retained P.second) d=oppositeMax)
    (weight : TeamC32Swap.pairWeight G P.first P.second=31) :
    4*G.edgeCount≤1030 := by
  let R := P.retained
  let A := contacts G R P.first
  let B := contacts G R P.second
  let D (i : I) := rimDeg G R (i-d)
  have cap (i : I) : D (i+1)+D (i+2)≤33 := by
    dsimp only [D]
    rw [←translate_add,←translate_add]
    exact general G P avoid (i-d)
  have pay (i : I) (hi : i∈exchangeable maximumIndependent oppositeMax) :
      D (i+1)+D (i+2)≤31 := by
    have h : i-d∈exchangeable A B := by
      rw [←aShape,←bShape,exchangeable,mem_union,mem_inter,mem_inter,
        shifted,shifted,shifted,shifted] at hi
      simpa only [exchangeable,mem_union,mem_inter,shifted,sub_sub,
        add_comm d (-3)] using hi
    dsimp only [D]
    rw [←translate_add,←translate_add]
    simpa only [weight] using cheap G P best (i-d) h
  have capD := high_sum_cap (deg:=D) cap pay (gaps G P avoid d aShape bShape)
  have trans : (∑ i, D i) = ∑ i, rimDeg G R i := by
    have eq : (∑ i, rimDeg G R (i+(-d))) = ∑ i, rimDeg G R i :=
      Equiv.sum_comp (Equiv.addRight (-d)) (rimDeg G R)
    simpa only [D,sub_eq_add_neg] using eq
  rw [trans] at capD
  have edges := edge_sum G R P.first P.second P.different P.freshFirst P.freshSecond
  rw [weight] at edges
  omega

private def reverse {G : Graph 33} (P : C13HamiltonianPredecessors.Two G) :
    C13HamiltonianPredecessors.Two G :=
  ⟨P.retained,P.second,P.first,P.different.symm,(relation G).symmetric P.edge,
    P.freshSecond,P.freshFirst,by rw [Nat.add_comm];exact P.lower⟩

private theorem reversed_best {G : Graph 33} {P : C13HamiltonianPredecessors.Two G}
    (best : TeamC32Swap.Maximal G P) : TeamC32Swap.Maximal G (reverse P) := by
  intro Q
  have base := best Q
  unfold TeamC32Swap.pairWeight at base ⊢
  dsimp only [reverse]
  rw [Nat.add_comm ((relation G).degreeIn (List.finRange 33) P.second)]
  exact base

theorem base : TeamC32Hamiltonian.Base33 := by
  intro G _ dense hamiltonian
  by_contra avoid
  obtain ⟨P,best⟩ := TeamC32Swap.recruit_maximal G hamiltonian avoid dense
  let A := contacts G P.retained P.first
  let B := contacts G P.retained P.second
  have ha : Disjoint A (shift A 1) := separated G P.retained P.first P.freshFirst avoid
  have hb : Disjoint B (shift B 1) := separated G P.retained P.second P.freshSecond avoid
  have ab : Disjoint (shift A 2) B :=
    cross G P.retained P.first P.second P.different P.freshFirst P.freshSecond P.edge avoid
  have ba : Disjoint (shift B 2) A :=
    cross G P.retained P.second P.first P.different.symm P.freshSecond P.freshFirst
      ((relation G).symmetric P.edge) avoid
  have abs : Disjoint (shift A (-2)) B := by
    have p := (translate_disjoint (d:=(-2:I)) ba).symm
    rw [shift_add,show (-2:I)+2=0 by decide,shift_zero] at p
    exact p
  have bound := upper_pair ha hb ab abs
  have credit : TeamC32Swap.pairWeight G P.first P.second=A.card+B.card+2 :=
    weight_eq G P.retained P.first P.second P.different P.freshFirst P.freshSecond P.edge
  have w := P.lower
  change 33-3≤TeamC32Swap.pairWeight G P.first P.second at w
  by_cases small : A.card+B.card=28
  · have weight : TeamC32Swap.pairWeight G P.first P.second=30 := by omega
    have low := low_sum_cap (deg:=rimDeg G P.retained) ha hb ab ba small
      (general G P avoid) (fun i h=>by simpa only [weight] using cheap G P best i h)
    have edges := edge_sum G P.retained P.first P.second P.different P.freshFirst P.freshSecond
    rw [weight] at edges
    omega
  have weight : TeamC32Swap.pairWeight G P.first P.second=31 := by omega
  rcases normalize_high ha hb ab abs (by omega) with ⟨d,pa,pb⟩|⟨d,pb,pa⟩
  · have e := high G P best avoid d pa pb weight
    omega
  have wt : TeamC32Swap.pairWeight G (reverse P).first (reverse P).second=31 := by
    simpa only [TeamC32Swap.pairWeight,reverse,Nat.add_comm] using weight
  have e := high G (reverse P) (reversed_best best) avoid d pb pa wt
  omega

#print axioms base
end Erdos556External.TeamC32Base
