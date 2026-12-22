module

import all TeamC44InsertBounds

/-! Private Erdős #556 collaboration under Christian Hissibini.
Close the odd Hamiltonian boundary from the order-45 contact profiles. -/
namespace Erdos556External.TeamC44Base

open RamseyC12 C12RostaFrame C12ShortCircumference
open RamseyC9 (cycleStep)
open TeamC44PairCount TeamC44Contacts TeamC44Insert TeamC44InsertBounds
open Finset
open scoped BigOperators
set_option autoImplicit false

private theorem exceptional_slots :
    (0:I)∈maximumIndependent ∧ (1:I)∈oppositeMax ∧
    (39:I)∈oppositeMax ∧ (40:I)∈maximumIndependent ∧
    (41:I)∉maximumIndependent ∧ (42:I)∉maximumIndependent ∧
    (42:I)∉oppositeMax := by decide

private theorem translate_add (i j d : I) : (i-d)+j=(i+j)-d := by
  rw [sub_eq_add_neg,sub_eq_add_neg,add_right_comm]

private theorem placed (G : Graph 45) (R : Rim G 43) (d u : I) (a b : Fin 45)
    {W : Rim G 45} (hw : ∀ k,W.vertices k=labels G R (index (u-d)) a b k)
    (k : Fin 45) (h : k.val<43) :
    W.vertices k=R.vertices (index ((u+1+(k.val:I))-d)) := by
  rw [hw,interior_label G R (u-d) a b k h,translate_add,translate_add]

private theorem gaps (G : Graph 45) (P : C13HamiltonianPredecessors.Two G)
    (avoid : ¬G.ContainsCycle 44) (d : I)
    (aShape : shift (contacts G P.retained P.first) d=maximumIndependent)
    (bShape : shift (contacts G P.retained P.second) d=oppositeMax)
    (i : I) (member : i∈nearGap) :
    rimDeg G P.retained ((i+1)-d)+rimDeg G P.retained ((i+2)-d) ≤44 := by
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
  have before' : (39:I)-d∈contacts G R b := (translateB _).mp exceptional_slots.2.2.1
  have after' : ((39:I)-d)+1∈contacts G R a := by
    rw [translate_add,show (39:I)+1=40 by decide]
    exact (translateA _).mp exceptional_slots.2.2.2.1
  obtain ⟨V,hv⟩ := with_slot G R P.different.symm P.freshSecond P.freshFirst
    ((relation G).symmetric P.edge) before' after'
  have uAt40 := placed G R d 0 a b hu (39:Fin 45) (by decide)
  have uAt41 := placed G R d 0 a b hu (40:Fin 45) (by decide)
  have uAt42 := placed G R d 0 a b hu (41:Fin 45) (by decide)
  have vAt42 := placed G R d 39 b a hv (2:Fin 45) (by decide)
  have vAtZero := placed G R d 39 b a hv (3:Fin 45) (by decide)
  change U.vertices 39=R.vertices (index ((40:I)-d)) at uAt40
  change U.vertices 40=R.vertices (index ((41:I)-d)) at uAt41
  change U.vertices 41=R.vertices (index ((42:I)-d)) at uAt42
  change V.vertices 2=R.vertices (index ((42:I)-d)) at vAt42
  change V.vertices 3=R.vertices (index ((0:I)-d)) at vAtZero
  have uFirst : U.vertices 43=a := by
    rw [hu]
    exact ite_eq_right (by decide : ¬(43:Fin 45).val<43) |>.trans (ite_eq_left rfl)
  have uSecond : U.vertices 44=b := by
    rw [hu]
    exact ite_eq_right (by decide : ¬(44:Fin 45).val<43) |>.trans (ite_eq_right (by decide))
  have vSecond : V.vertices 44=a := by
    rw [hv]
    exact ite_eq_right (by decide : ¬(44:Fin 45).val<43) |>.trans (ite_eq_right (by decide))
  have absentA41 : ¬(relation G).Adj (R.vertices (index ((41:I)-d))) a :=
    fun e=>exceptional_slots.2.2.2.2.1 ((translateA 41).mpr (touches.mpr ((relation G).symmetric e)))
  have absentA42 : ¬(relation G).Adj (R.vertices (index ((42:I)-d))) a :=
    fun e=>exceptional_slots.2.2.2.2.2.1 ((translateA 42).mpr (touches.mpr ((relation G).symmetric e)))
  have absentB42 : ¬(relation G).Adj (R.vertices (index ((42:I)-d))) b :=
    fun e=>exceptional_slots.2.2.2.2.2.2 ((translateB 42).mpr (touches.mpr ((relation G).symmetric e)))
  simp only [nearGap,mem_insert,mem_singleton] at member
  rcases member with rfl|rfl|rfl
  · have p := (rim_degree G U avoid 40).2
    change (45≤deg G (U.vertices 39)+deg G (U.vertices 40) → _ ∧
      (relation G).Adj (U.vertices 40) (U.vertices 43)) at p
    rw [uAt40,uAt41,uFirst] at p
    change deg G (R.vertices (index ((40:I)-d)))+deg G (R.vertices (index ((41:I)-d)))≤44
    by_contra! h
    exact absentA41 (p h).2
  · have p := (rim_degree G U avoid 41).2
    change (45≤deg G (U.vertices 40)+deg G (U.vertices 41) → _ ∧
      (relation G).Adj (U.vertices 41) (U.vertices 44)) at p
    rw [uAt41,uAt42,uSecond] at p
    change deg G (R.vertices (index ((41:I)-d)))+deg G (R.vertices (index ((42:I)-d)))≤44
    by_contra! h
    exact absentB42 (p h).2
  have p := (rim_degree G V avoid 3).2
  change (45≤deg G (V.vertices 2)+deg G (V.vertices 3) →
    (relation G).Adj (V.vertices 2) (V.vertices 44) ∧ _) at p
  rw [vAt42,vAtZero,vSecond] at p
  change deg G (R.vertices (index ((42:I)-d)))+deg G (R.vertices (index ((0:I)-d)))≤44
  by_contra! h
  exact absentA42 (p h).1

private theorem high (G : Graph 45) (P : C13HamiltonianPredecessors.Two G)
    (best : TeamC44Swap.Maximal G P) (avoid : ¬G.ContainsCycle 44) (d : I)
    (aShape : shift (contacts G P.retained P.first) d=maximumIndependent)
    (bShape : shift (contacts G P.retained P.second) d=oppositeMax)
    (weight : TeamC44Swap.pairWeight G P.first P.second=43) :
    4*G.edgeCount≤1942 := by
  let R := P.retained
  let A := contacts G R P.first
  let B := contacts G R P.second
  let D (i : I) := rimDeg G R (i-d)
  have cap (i : I) : D (i+1)+D (i+2)≤45 := by
    dsimp only [D]
    rw [←translate_add,←translate_add]
    exact general G P avoid (i-d)
  have pay (i : I) (hi : i∈exchangeable maximumIndependent oppositeMax) :
      D (i+1)+D (i+2)≤43 := by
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

private def reverse {G : Graph 45} (P : C13HamiltonianPredecessors.Two G) :
    C13HamiltonianPredecessors.Two G :=
  ⟨P.retained,P.second,P.first,P.different.symm,(relation G).symmetric P.edge,
    P.freshSecond,P.freshFirst,by rw [Nat.add_comm];exact P.lower⟩

private theorem reversed_best {G : Graph 45} {P : C13HamiltonianPredecessors.Two G}
    (best : TeamC44Swap.Maximal G P) : TeamC44Swap.Maximal G (reverse P) := by
  intro Q
  have base := best Q
  unfold TeamC44Swap.pairWeight at base ⊢
  dsimp only [reverse]
  rw [Nat.add_comm ((relation G).degreeIn (List.finRange 45) P.second)]
  exact base

theorem base : TeamC44Hamiltonian.Base45 := by
  intro G _ dense hamiltonian
  by_contra avoid
  obtain ⟨P,best⟩ := TeamC44Swap.recruit_maximal G hamiltonian avoid dense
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
  have credit : TeamC44Swap.pairWeight G P.first P.second=A.card+B.card+2 :=
    weight_eq G P.retained P.first P.second P.different P.freshFirst P.freshSecond P.edge
  have w := P.lower
  change 45-3≤TeamC44Swap.pairWeight G P.first P.second at w
  by_cases small : A.card+B.card=40
  · have weight : TeamC44Swap.pairWeight G P.first P.second=42 := by omega
    have low := low_sum_cap (deg:=rimDeg G P.retained) ha hb ab ba small
      (general G P avoid) (fun i h=>by simpa only [weight] using cheap G P best i h)
    have edges := edge_sum G P.retained P.first P.second P.different P.freshFirst P.freshSecond
    rw [weight] at edges
    omega
  have weight : TeamC44Swap.pairWeight G P.first P.second=43 := by omega
  rcases normalize_high ha hb ab abs (by omega) with ⟨d,pa,pb⟩|⟨d,pb,pa⟩
  · have e := high G P best avoid d pa pb weight
    omega
  have wt : TeamC44Swap.pairWeight G (reverse P).first (reverse P).second=43 := by
    simpa only [TeamC44Swap.pairWeight,reverse,Nat.add_comm] using weight
  have e := high G (reverse P) (reversed_best best) avoid d pb pa wt
  omega

theorem exceptional_cap (G : RamseyC9.Graph 87)
    (absent : ¬ ExteriorBlockReduction.ContainsExact G 44) : G.edgeCount≤1850 :=
  TeamC44Hamiltonian.exceptional_cap base G absent

#print axioms base
#print axioms exceptional_cap

end Erdos556External.TeamC44Base
