module

import all TeamC52InsertBounds

/-! Private Erdős #556 collaboration under Christian Hissibini.
Close the odd Hamiltonian boundary from the order-53 contact profiles. -/
namespace Erdos556External.TeamC52Base

open RamseyC12 C12RostaFrame C12ShortCircumference
open RamseyC9 (cycleStep)
open TeamC52PairCount TeamC52Contacts TeamC52Insert TeamC52InsertBounds
open Finset
open scoped BigOperators
set_option autoImplicit false

private theorem exceptional_slots :
    (0:I)∈maximumIndependent ∧ (1:I)∈oppositeMax ∧
    (47:I)∈oppositeMax ∧ (48:I)∈maximumIndependent ∧
    (49:I)∉maximumIndependent ∧ (50:I)∉maximumIndependent ∧
    (50:I)∉oppositeMax := by decide

private theorem translate_add (i j d : I) : (i-d)+j=(i+j)-d := by
  rw [sub_eq_add_neg,sub_eq_add_neg,add_right_comm]

private theorem placed (G : Graph 53) (R : Rim G 51) (d u : I) (a b : Fin 53)
    {W : Rim G 53} (hw : ∀ k,W.vertices k=labels G R (index (u-d)) a b k)
    (k : Fin 53) (h : k.val<51) :
    W.vertices k=R.vertices (index ((u+1+(k.val:I))-d)) := by
  rw [hw,interior_label G R (u-d) a b k h,translate_add,translate_add]

private theorem gaps (G : Graph 53) (P : C13HamiltonianPredecessors.Two G)
    (avoid : ¬G.ContainsCycle 52) (d : I)
    (aShape : shift (contacts G P.retained P.first) d=maximumIndependent)
    (bShape : shift (contacts G P.retained P.second) d=oppositeMax)
    (i : I) (member : i∈nearGap) :
    rimDeg G P.retained ((i+1)-d)+rimDeg G P.retained ((i+2)-d) ≤52 := by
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
  have before' : (47:I)-d∈contacts G R b := (translateB _).mp exceptional_slots.2.2.1
  have after' : ((47:I)-d)+1∈contacts G R a := by
    rw [translate_add,show (47:I)+1=48 by decide]
    exact (translateA _).mp exceptional_slots.2.2.2.1
  obtain ⟨V,hv⟩ := with_slot G R P.different.symm P.freshSecond P.freshFirst
    ((relation G).symmetric P.edge) before' after'
  have uAt48 := placed G R d 0 a b hu (47:Fin 53) (by decide)
  have uAt49 := placed G R d 0 a b hu (48:Fin 53) (by decide)
  have uAt50 := placed G R d 0 a b hu (49:Fin 53) (by decide)
  have vAt50 := placed G R d 47 b a hv (2:Fin 53) (by decide)
  have vAtZero := placed G R d 47 b a hv (3:Fin 53) (by decide)
  change U.vertices 47=R.vertices (index ((48:I)-d)) at uAt48
  change U.vertices 48=R.vertices (index ((49:I)-d)) at uAt49
  change U.vertices 49=R.vertices (index ((50:I)-d)) at uAt50
  change V.vertices 2=R.vertices (index ((50:I)-d)) at vAt50
  change V.vertices 3=R.vertices (index ((0:I)-d)) at vAtZero
  have uFirst : U.vertices 51=a := by
    rw [hu]
    exact ite_eq_right (by decide : ¬(51:Fin 53).val<51) |>.trans (ite_eq_left rfl)
  have uSecond : U.vertices 52=b := by
    rw [hu]
    exact ite_eq_right (by decide : ¬(52:Fin 53).val<51) |>.trans (ite_eq_right (by decide))
  have vSecond : V.vertices 52=a := by
    rw [hv]
    exact ite_eq_right (by decide : ¬(52:Fin 53).val<51) |>.trans (ite_eq_right (by decide))
  have absentA49 : ¬(relation G).Adj (R.vertices (index ((49:I)-d))) a :=
    fun e=>exceptional_slots.2.2.2.2.1 ((translateA 49).mpr (touches.mpr ((relation G).symmetric e)))
  have absentA50 : ¬(relation G).Adj (R.vertices (index ((50:I)-d))) a :=
    fun e=>exceptional_slots.2.2.2.2.2.1 ((translateA 50).mpr (touches.mpr ((relation G).symmetric e)))
  have absentB50 : ¬(relation G).Adj (R.vertices (index ((50:I)-d))) b :=
    fun e=>exceptional_slots.2.2.2.2.2.2 ((translateB 50).mpr (touches.mpr ((relation G).symmetric e)))
  simp only [nearGap,mem_insert,mem_singleton] at member
  rcases member with rfl|rfl|rfl
  · have p := (rim_degree G U avoid 48).2
    change (53≤deg G (U.vertices 47)+deg G (U.vertices 48) → _ ∧
      (relation G).Adj (U.vertices 48) (U.vertices 51)) at p
    rw [uAt48,uAt49,uFirst] at p
    change deg G (R.vertices (index ((48:I)-d)))+deg G (R.vertices (index ((49:I)-d)))≤52
    by_contra! h
    exact absentA49 (p h).2
  · have p := (rim_degree G U avoid 49).2
    change (53≤deg G (U.vertices 48)+deg G (U.vertices 49) → _ ∧
      (relation G).Adj (U.vertices 49) (U.vertices 52)) at p
    rw [uAt49,uAt50,uSecond] at p
    change deg G (R.vertices (index ((49:I)-d)))+deg G (R.vertices (index ((50:I)-d)))≤52
    by_contra! h
    exact absentB50 (p h).2
  have p := (rim_degree G V avoid 3).2
  change (53≤deg G (V.vertices 2)+deg G (V.vertices 3) →
    (relation G).Adj (V.vertices 2) (V.vertices 52) ∧ _) at p
  rw [vAt50,vAtZero,vSecond] at p
  change deg G (R.vertices (index ((50:I)-d)))+deg G (R.vertices (index ((0:I)-d)))≤52
  by_contra! h
  exact absentA50 (p h).1

private theorem high (G : Graph 53) (P : C13HamiltonianPredecessors.Two G)
    (best : TeamC52Swap.Maximal G P) (avoid : ¬G.ContainsCycle 52) (d : I)
    (aShape : shift (contacts G P.retained P.first) d=maximumIndependent)
    (bShape : shift (contacts G P.retained P.second) d=oppositeMax)
    (weight : TeamC52Swap.pairWeight G P.first P.second=51) :
    4*G.edgeCount≤2710 := by
  let R := P.retained
  let A := contacts G R P.first
  let B := contacts G R P.second
  let D (i : I) := rimDeg G R (i-d)
  have cap (i : I) : D (i+1)+D (i+2)≤53 := by
    dsimp only [D]
    rw [←translate_add,←translate_add]
    exact general G P avoid (i-d)
  have pay (i : I) (hi : i∈exchangeable maximumIndependent oppositeMax) :
      D (i+1)+D (i+2)≤51 := by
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

private def reverse {G : Graph 53} (P : C13HamiltonianPredecessors.Two G) :
    C13HamiltonianPredecessors.Two G :=
  ⟨P.retained,P.second,P.first,P.different.symm,(relation G).symmetric P.edge,
    P.freshSecond,P.freshFirst,by rw [Nat.add_comm];exact P.lower⟩

private theorem reversed_best {G : Graph 53} {P : C13HamiltonianPredecessors.Two G}
    (best : TeamC52Swap.Maximal G P) : TeamC52Swap.Maximal G (reverse P) := by
  intro Q
  have base := best Q
  unfold TeamC52Swap.pairWeight at base ⊢
  dsimp only [reverse]
  rw [Nat.add_comm ((relation G).degreeIn (List.finRange 53) P.second)]
  exact base

theorem base : TeamC52Hamiltonian.Base53 := by
  intro G _ dense hamiltonian
  by_contra avoid
  obtain ⟨P,best⟩ := TeamC52Swap.recruit_maximal G hamiltonian avoid dense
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
  have credit : TeamC52Swap.pairWeight G P.first P.second=A.card+B.card+2 :=
    weight_eq G P.retained P.first P.second P.different P.freshFirst P.freshSecond P.edge
  have w := P.lower
  change 53-3≤TeamC52Swap.pairWeight G P.first P.second at w
  by_cases small : A.card+B.card=48
  · have weight : TeamC52Swap.pairWeight G P.first P.second=50 := by omega
    have low := low_sum_cap (deg:=rimDeg G P.retained) ha hb ab ba small
      (general G P avoid) (fun i h=>by simpa only [weight] using cheap G P best i h)
    have edges := edge_sum G P.retained P.first P.second P.different P.freshFirst P.freshSecond
    rw [weight] at edges
    omega
  have weight : TeamC52Swap.pairWeight G P.first P.second=51 := by omega
  rcases normalize_high ha hb ab abs (by omega) with ⟨d,pa,pb⟩|⟨d,pb,pa⟩
  · have e := high G P best avoid d pa pb weight
    omega
  have wt : TeamC52Swap.pairWeight G (reverse P).first (reverse P).second=51 := by
    simpa only [TeamC52Swap.pairWeight,reverse,Nat.add_comm] using weight
  have e := high G (reverse P) (reversed_best best) avoid d pb pa wt
  omega

theorem exceptional_cap (G : RamseyC9.Graph 103)
    (absent : ¬ ExteriorBlockReduction.ContainsExact G 52) : G.edgeCount≤2602 :=
  TeamC52Hamiltonian.exceptional_cap base G absent

#print axioms base
#print axioms exceptional_cap

end Erdos556External.TeamC52Base
