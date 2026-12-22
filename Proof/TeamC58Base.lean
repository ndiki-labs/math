module

import all TeamC58InsertBounds

/-! Private Erdős #556 collaboration under Christian Hissibini.
Close the odd Hamiltonian boundary from the order-59 contact profiles. -/
namespace Erdos556External.TeamC58Base

open RamseyC12 C12RostaFrame C12ShortCircumference
open RamseyC9 (cycleStep)
open TeamC58PairCount TeamC58Contacts TeamC58Insert TeamC58InsertBounds
open Finset
open scoped BigOperators
set_option autoImplicit false

private theorem exceptional_slots :
    (0:I)∈maximumIndependent ∧ (1:I)∈oppositeMax ∧
    (53:I)∈oppositeMax ∧ (54:I)∈maximumIndependent ∧
    (55:I)∉maximumIndependent ∧ (56:I)∉maximumIndependent ∧
    (56:I)∉oppositeMax := by decide

private theorem translate_add (i j d : I) : (i-d)+j=(i+j)-d := by
  rw [sub_eq_add_neg,sub_eq_add_neg,add_right_comm]

private theorem placed (G : Graph 59) (R : Rim G 57) (d u : I) (a b : Fin 59)
    {W : Rim G 59} (hw : ∀ k,W.vertices k=labels G R (index (u-d)) a b k)
    (k : Fin 59) (h : k.val<57) :
    W.vertices k=R.vertices (index ((u+1+(k.val:I))-d)) := by
  rw [hw,interior_label G R (u-d) a b k h,translate_add,translate_add]

private theorem gaps (G : Graph 59) (P : C13HamiltonianPredecessors.Two G)
    (avoid : ¬G.ContainsCycle 58) (d : I)
    (aShape : shift (contacts G P.retained P.first) d=maximumIndependent)
    (bShape : shift (contacts G P.retained P.second) d=oppositeMax)
    (i : I) (member : i∈nearGap) :
    rimDeg G P.retained ((i+1)-d)+rimDeg G P.retained ((i+2)-d) ≤58 := by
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
  have before' : (53:I)-d∈contacts G R b := (translateB _).mp exceptional_slots.2.2.1
  have after' : ((53:I)-d)+1∈contacts G R a := by
    rw [translate_add,show (53:I)+1=54 by decide]
    exact (translateA _).mp exceptional_slots.2.2.2.1
  obtain ⟨V,hv⟩ := with_slot G R P.different.symm P.freshSecond P.freshFirst
    ((relation G).symmetric P.edge) before' after'
  have uAt54 := placed G R d 0 a b hu (53:Fin 59) (by decide)
  have uAt55 := placed G R d 0 a b hu (54:Fin 59) (by decide)
  have uAt56 := placed G R d 0 a b hu (55:Fin 59) (by decide)
  have vAt56 := placed G R d 53 b a hv (2:Fin 59) (by decide)
  have vAtZero := placed G R d 53 b a hv (3:Fin 59) (by decide)
  change U.vertices 53=R.vertices (index ((54:I)-d)) at uAt54
  change U.vertices 54=R.vertices (index ((55:I)-d)) at uAt55
  change U.vertices 55=R.vertices (index ((56:I)-d)) at uAt56
  change V.vertices 2=R.vertices (index ((56:I)-d)) at vAt56
  change V.vertices 3=R.vertices (index ((0:I)-d)) at vAtZero
  have uFirst : U.vertices 57=a := by
    rw [hu]
    exact ite_eq_right (by decide : ¬(57:Fin 59).val<57) |>.trans (ite_eq_left rfl)
  have uSecond : U.vertices 58=b := by
    rw [hu]
    exact ite_eq_right (by decide : ¬(58:Fin 59).val<57) |>.trans (ite_eq_right (by decide))
  have vSecond : V.vertices 58=a := by
    rw [hv]
    exact ite_eq_right (by decide : ¬(58:Fin 59).val<57) |>.trans (ite_eq_right (by decide))
  have absentA55 : ¬(relation G).Adj (R.vertices (index ((55:I)-d))) a :=
    fun e=>exceptional_slots.2.2.2.2.1 ((translateA 55).mpr (touches.mpr ((relation G).symmetric e)))
  have absentA56 : ¬(relation G).Adj (R.vertices (index ((56:I)-d))) a :=
    fun e=>exceptional_slots.2.2.2.2.2.1 ((translateA 56).mpr (touches.mpr ((relation G).symmetric e)))
  have absentB56 : ¬(relation G).Adj (R.vertices (index ((56:I)-d))) b :=
    fun e=>exceptional_slots.2.2.2.2.2.2 ((translateB 56).mpr (touches.mpr ((relation G).symmetric e)))
  simp only [nearGap,mem_insert,mem_singleton] at member
  rcases member with rfl|rfl|rfl
  · have p := (rim_degree G U avoid 54).2
    change (59≤deg G (U.vertices 53)+deg G (U.vertices 54) → _ ∧
      (relation G).Adj (U.vertices 54) (U.vertices 57)) at p
    rw [uAt54,uAt55,uFirst] at p
    change deg G (R.vertices (index ((54:I)-d)))+deg G (R.vertices (index ((55:I)-d)))≤58
    by_contra! h
    exact absentA55 (p h).2
  · have p := (rim_degree G U avoid 55).2
    change (59≤deg G (U.vertices 54)+deg G (U.vertices 55) → _ ∧
      (relation G).Adj (U.vertices 55) (U.vertices 58)) at p
    rw [uAt55,uAt56,uSecond] at p
    change deg G (R.vertices (index ((55:I)-d)))+deg G (R.vertices (index ((56:I)-d)))≤58
    by_contra! h
    exact absentB56 (p h).2
  have p := (rim_degree G V avoid 3).2
  change (59≤deg G (V.vertices 2)+deg G (V.vertices 3) →
    (relation G).Adj (V.vertices 2) (V.vertices 58) ∧ _) at p
  rw [vAt56,vAtZero,vSecond] at p
  change deg G (R.vertices (index ((56:I)-d)))+deg G (R.vertices (index ((0:I)-d)))≤58
  by_contra! h
  exact absentA56 (p h).1

private theorem high (G : Graph 59) (P : C13HamiltonianPredecessors.Two G)
    (best : TeamC58Swap.Maximal G P) (avoid : ¬G.ContainsCycle 58) (d : I)
    (aShape : shift (contacts G P.retained P.first) d=maximumIndependent)
    (bShape : shift (contacts G P.retained P.second) d=oppositeMax)
    (weight : TeamC58Swap.pairWeight G P.first P.second=57) :
    4*G.edgeCount≤3370 := by
  let R := P.retained
  let A := contacts G R P.first
  let B := contacts G R P.second
  let D (i : I) := rimDeg G R (i-d)
  have cap (i : I) : D (i+1)+D (i+2)≤59 := by
    dsimp only [D]
    rw [←translate_add,←translate_add]
    exact general G P avoid (i-d)
  have pay (i : I) (hi : i∈exchangeable maximumIndependent oppositeMax) :
      D (i+1)+D (i+2)≤57 := by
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

private def reverse {G : Graph 59} (P : C13HamiltonianPredecessors.Two G) :
    C13HamiltonianPredecessors.Two G :=
  ⟨P.retained,P.second,P.first,P.different.symm,(relation G).symmetric P.edge,
    P.freshSecond,P.freshFirst,by rw [Nat.add_comm];exact P.lower⟩

private theorem reversed_best {G : Graph 59} {P : C13HamiltonianPredecessors.Two G}
    (best : TeamC58Swap.Maximal G P) : TeamC58Swap.Maximal G (reverse P) := by
  intro Q
  have base := best Q
  unfold TeamC58Swap.pairWeight at base ⊢
  dsimp only [reverse]
  rw [Nat.add_comm ((relation G).degreeIn (List.finRange 59) P.second)]
  exact base

theorem base : TeamC58Hamiltonian.Base59 := by
  intro G _ dense hamiltonian
  by_contra avoid
  obtain ⟨P,best⟩ := TeamC58Swap.recruit_maximal G hamiltonian avoid dense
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
  have credit : TeamC58Swap.pairWeight G P.first P.second=A.card+B.card+2 :=
    weight_eq G P.retained P.first P.second P.different P.freshFirst P.freshSecond P.edge
  have w := P.lower
  change 59-3≤TeamC58Swap.pairWeight G P.first P.second at w
  by_cases small : A.card+B.card=54
  · have weight : TeamC58Swap.pairWeight G P.first P.second=56 := by omega
    have low := low_sum_cap (deg:=rimDeg G P.retained) ha hb ab ba small
      (general G P avoid) (fun i h=>by simpa only [weight] using cheap G P best i h)
    have edges := edge_sum G P.retained P.first P.second P.different P.freshFirst P.freshSecond
    rw [weight] at edges
    omega
  have weight : TeamC58Swap.pairWeight G P.first P.second=57 := by omega
  rcases normalize_high ha hb ab abs (by omega) with ⟨d,pa,pb⟩|⟨d,pb,pa⟩
  · have e := high G P best avoid d pa pb weight
    omega
  have wt : TeamC58Swap.pairWeight G (reverse P).first (reverse P).second=57 := by
    simpa only [TeamC58Swap.pairWeight,reverse,Nat.add_comm] using weight
  have e := high G (reverse P) (reversed_best best) avoid d pb pa wt
  omega

theorem exceptional_cap (G : RamseyC9.Graph 115)
    (absent : ¬ ExteriorBlockReduction.ContainsExact G 58) : G.edgeCount≤3250 :=
  TeamC58Hamiltonian.exceptional_cap base G absent

#print axioms base
#print axioms exceptional_cap

end Erdos556External.TeamC58Base
