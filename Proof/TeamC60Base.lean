module

import all TeamC60InsertBounds

/-! Private Erdős #556 collaboration under Christian Hissibini.
Close the odd Hamiltonian boundary from the order-61 contact profiles. -/
namespace Erdos556External.TeamC60Base

open RamseyC12 C12RostaFrame C12ShortCircumference
open RamseyC9 (cycleStep)
open TeamC60PairCount TeamC60Contacts TeamC60Insert TeamC60InsertBounds
open Finset
open scoped BigOperators
set_option autoImplicit false

private theorem exceptional_slots :
    (0:I)∈maximumIndependent ∧ (1:I)∈oppositeMax ∧
    (55:I)∈oppositeMax ∧ (56:I)∈maximumIndependent ∧
    (57:I)∉maximumIndependent ∧ (58:I)∉maximumIndependent ∧
    (58:I)∉oppositeMax := by decide

private theorem translate_add (i j d : I) : (i-d)+j=(i+j)-d := by
  rw [sub_eq_add_neg,sub_eq_add_neg,add_right_comm]

private theorem placed (G : Graph 61) (R : Rim G 59) (d u : I) (a b : Fin 61)
    {W : Rim G 61} (hw : ∀ k,W.vertices k=labels G R (index (u-d)) a b k)
    (k : Fin 61) (h : k.val<59) :
    W.vertices k=R.vertices (index ((u+1+(k.val:I))-d)) := by
  rw [hw,interior_label G R (u-d) a b k h,translate_add,translate_add]

private theorem gaps (G : Graph 61) (P : C13HamiltonianPredecessors.Two G)
    (avoid : ¬G.ContainsCycle 60) (d : I)
    (aShape : shift (contacts G P.retained P.first) d=maximumIndependent)
    (bShape : shift (contacts G P.retained P.second) d=oppositeMax)
    (i : I) (member : i∈nearGap) :
    rimDeg G P.retained ((i+1)-d)+rimDeg G P.retained ((i+2)-d) ≤60 := by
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
  have before' : (55:I)-d∈contacts G R b := (translateB _).mp exceptional_slots.2.2.1
  have after' : ((55:I)-d)+1∈contacts G R a := by
    rw [translate_add,show (55:I)+1=56 by decide]
    exact (translateA _).mp exceptional_slots.2.2.2.1
  obtain ⟨V,hv⟩ := with_slot G R P.different.symm P.freshSecond P.freshFirst
    ((relation G).symmetric P.edge) before' after'
  have uAt56 := placed G R d 0 a b hu (55:Fin 61) (by decide)
  have uAt57 := placed G R d 0 a b hu (56:Fin 61) (by decide)
  have uAt58 := placed G R d 0 a b hu (57:Fin 61) (by decide)
  have vAt58 := placed G R d 55 b a hv (2:Fin 61) (by decide)
  have vAtZero := placed G R d 55 b a hv (3:Fin 61) (by decide)
  change U.vertices 55=R.vertices (index ((56:I)-d)) at uAt56
  change U.vertices 56=R.vertices (index ((57:I)-d)) at uAt57
  change U.vertices 57=R.vertices (index ((58:I)-d)) at uAt58
  change V.vertices 2=R.vertices (index ((58:I)-d)) at vAt58
  change V.vertices 3=R.vertices (index ((0:I)-d)) at vAtZero
  have uFirst : U.vertices 59=a := by
    rw [hu]
    exact ite_eq_right (by decide : ¬(59:Fin 61).val<59) |>.trans (ite_eq_left rfl)
  have uSecond : U.vertices 60=b := by
    rw [hu]
    exact ite_eq_right (by decide : ¬(60:Fin 61).val<59) |>.trans (ite_eq_right (by decide))
  have vSecond : V.vertices 60=a := by
    rw [hv]
    exact ite_eq_right (by decide : ¬(60:Fin 61).val<59) |>.trans (ite_eq_right (by decide))
  have absentA57 : ¬(relation G).Adj (R.vertices (index ((57:I)-d))) a :=
    fun e=>exceptional_slots.2.2.2.2.1 ((translateA 57).mpr (touches.mpr ((relation G).symmetric e)))
  have absentA58 : ¬(relation G).Adj (R.vertices (index ((58:I)-d))) a :=
    fun e=>exceptional_slots.2.2.2.2.2.1 ((translateA 58).mpr (touches.mpr ((relation G).symmetric e)))
  have absentB58 : ¬(relation G).Adj (R.vertices (index ((58:I)-d))) b :=
    fun e=>exceptional_slots.2.2.2.2.2.2 ((translateB 58).mpr (touches.mpr ((relation G).symmetric e)))
  simp only [nearGap,mem_insert,mem_singleton] at member
  rcases member with rfl|rfl|rfl
  · have p := (rim_degree G U avoid 56).2
    change (61≤deg G (U.vertices 55)+deg G (U.vertices 56) → _ ∧
      (relation G).Adj (U.vertices 56) (U.vertices 59)) at p
    rw [uAt56,uAt57,uFirst] at p
    change deg G (R.vertices (index ((56:I)-d)))+deg G (R.vertices (index ((57:I)-d)))≤60
    by_contra! h
    exact absentA57 (p h).2
  · have p := (rim_degree G U avoid 57).2
    change (61≤deg G (U.vertices 56)+deg G (U.vertices 57) → _ ∧
      (relation G).Adj (U.vertices 57) (U.vertices 60)) at p
    rw [uAt57,uAt58,uSecond] at p
    change deg G (R.vertices (index ((57:I)-d)))+deg G (R.vertices (index ((58:I)-d)))≤60
    by_contra! h
    exact absentB58 (p h).2
  have p := (rim_degree G V avoid 3).2
  change (61≤deg G (V.vertices 2)+deg G (V.vertices 3) →
    (relation G).Adj (V.vertices 2) (V.vertices 60) ∧ _) at p
  rw [vAt58,vAtZero,vSecond] at p
  change deg G (R.vertices (index ((58:I)-d)))+deg G (R.vertices (index ((0:I)-d)))≤60
  by_contra! h
  exact absentA58 (p h).1

private theorem high (G : Graph 61) (P : C13HamiltonianPredecessors.Two G)
    (best : TeamC60Swap.Maximal G P) (avoid : ¬G.ContainsCycle 60) (d : I)
    (aShape : shift (contacts G P.retained P.first) d=maximumIndependent)
    (bShape : shift (contacts G P.retained P.second) d=oppositeMax)
    (weight : TeamC60Swap.pairWeight G P.first P.second=59) :
    4*G.edgeCount≤3606 := by
  let R := P.retained
  let A := contacts G R P.first
  let B := contacts G R P.second
  let D (i : I) := rimDeg G R (i-d)
  have cap (i : I) : D (i+1)+D (i+2)≤61 := by
    dsimp only [D]
    rw [←translate_add,←translate_add]
    exact general G P avoid (i-d)
  have pay (i : I) (hi : i∈exchangeable maximumIndependent oppositeMax) :
      D (i+1)+D (i+2)≤59 := by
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

private def reverse {G : Graph 61} (P : C13HamiltonianPredecessors.Two G) :
    C13HamiltonianPredecessors.Two G :=
  ⟨P.retained,P.second,P.first,P.different.symm,(relation G).symmetric P.edge,
    P.freshSecond,P.freshFirst,by rw [Nat.add_comm];exact P.lower⟩

private theorem reversed_best {G : Graph 61} {P : C13HamiltonianPredecessors.Two G}
    (best : TeamC60Swap.Maximal G P) : TeamC60Swap.Maximal G (reverse P) := by
  intro Q
  have base := best Q
  unfold TeamC60Swap.pairWeight at base ⊢
  dsimp only [reverse]
  rw [Nat.add_comm ((relation G).degreeIn (List.finRange 61) P.second)]
  exact base

theorem base : TeamC60Hamiltonian.Base61 := by
  intro G _ dense hamiltonian
  by_contra avoid
  obtain ⟨P,best⟩ := TeamC60Swap.recruit_maximal G hamiltonian avoid dense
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
  have credit : TeamC60Swap.pairWeight G P.first P.second=A.card+B.card+2 :=
    weight_eq G P.retained P.first P.second P.different P.freshFirst P.freshSecond P.edge
  have w := P.lower
  change 61-3≤TeamC60Swap.pairWeight G P.first P.second at w
  by_cases small : A.card+B.card=56
  · have weight : TeamC60Swap.pairWeight G P.first P.second=58 := by omega
    have low := low_sum_cap (deg:=rimDeg G P.retained) ha hb ab ba small
      (general G P avoid) (fun i h=>by simpa only [weight] using cheap G P best i h)
    have edges := edge_sum G P.retained P.first P.second P.different P.freshFirst P.freshSecond
    rw [weight] at edges
    omega
  have weight : TeamC60Swap.pairWeight G P.first P.second=59 := by omega
  rcases normalize_high ha hb ab abs (by omega) with ⟨d,pa,pb⟩|⟨d,pb,pa⟩
  · have e := high G P best avoid d pa pb weight
    omega
  have wt : TeamC60Swap.pairWeight G (reverse P).first (reverse P).second=59 := by
    simpa only [TeamC60Swap.pairWeight,reverse,Nat.add_comm] using weight
  have e := high G (reverse P) (reversed_best best) avoid d pb pa wt
  omega

theorem exceptional_cap (G : RamseyC9.Graph 119)
    (absent : ¬ ExteriorBlockReduction.ContainsExact G 60) : G.edgeCount≤3482 :=
  TeamC60Hamiltonian.exceptional_cap base G absent

#print axioms base
#print axioms exceptional_cap

end Erdos556External.TeamC60Base
