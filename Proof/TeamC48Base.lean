module

import all TeamC48InsertBounds

/-! Private Erdős #556 collaboration under Christian Hissibini.
Close the odd Hamiltonian boundary from the order-49 contact profiles. -/
namespace Erdos556External.TeamC48Base

open RamseyC12 C12RostaFrame C12ShortCircumference
open RamseyC9 (cycleStep)
open TeamC48PairCount TeamC48Contacts TeamC48Insert TeamC48InsertBounds
open Finset
open scoped BigOperators
set_option autoImplicit false

private theorem exceptional_slots :
    (0:I)∈maximumIndependent ∧ (1:I)∈oppositeMax ∧
    (43:I)∈oppositeMax ∧ (44:I)∈maximumIndependent ∧
    (45:I)∉maximumIndependent ∧ (46:I)∉maximumIndependent ∧
    (46:I)∉oppositeMax := by decide

private theorem translate_add (i j d : I) : (i-d)+j=(i+j)-d := by
  rw [sub_eq_add_neg,sub_eq_add_neg,add_right_comm]

private theorem placed (G : Graph 49) (R : Rim G 47) (d u : I) (a b : Fin 49)
    {W : Rim G 49} (hw : ∀ k,W.vertices k=labels G R (index (u-d)) a b k)
    (k : Fin 49) (h : k.val<47) :
    W.vertices k=R.vertices (index ((u+1+(k.val:I))-d)) := by
  rw [hw,interior_label G R (u-d) a b k h,translate_add,translate_add]

private theorem gaps (G : Graph 49) (P : C13HamiltonianPredecessors.Two G)
    (avoid : ¬G.ContainsCycle 48) (d : I)
    (aShape : shift (contacts G P.retained P.first) d=maximumIndependent)
    (bShape : shift (contacts G P.retained P.second) d=oppositeMax)
    (i : I) (member : i∈nearGap) :
    rimDeg G P.retained ((i+1)-d)+rimDeg G P.retained ((i+2)-d) ≤48 := by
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
  have before' : (43:I)-d∈contacts G R b := (translateB _).mp exceptional_slots.2.2.1
  have after' : ((43:I)-d)+1∈contacts G R a := by
    rw [translate_add,show (43:I)+1=44 by decide]
    exact (translateA _).mp exceptional_slots.2.2.2.1
  obtain ⟨V,hv⟩ := with_slot G R P.different.symm P.freshSecond P.freshFirst
    ((relation G).symmetric P.edge) before' after'
  have uAt44 := placed G R d 0 a b hu (43:Fin 49) (by decide)
  have uAt45 := placed G R d 0 a b hu (44:Fin 49) (by decide)
  have uAt46 := placed G R d 0 a b hu (45:Fin 49) (by decide)
  have vAt46 := placed G R d 43 b a hv (2:Fin 49) (by decide)
  have vAtZero := placed G R d 43 b a hv (3:Fin 49) (by decide)
  change U.vertices 43=R.vertices (index ((44:I)-d)) at uAt44
  change U.vertices 44=R.vertices (index ((45:I)-d)) at uAt45
  change U.vertices 45=R.vertices (index ((46:I)-d)) at uAt46
  change V.vertices 2=R.vertices (index ((46:I)-d)) at vAt46
  change V.vertices 3=R.vertices (index ((0:I)-d)) at vAtZero
  have uFirst : U.vertices 47=a := by
    rw [hu]
    exact ite_eq_right (by decide : ¬(47:Fin 49).val<47) |>.trans (ite_eq_left rfl)
  have uSecond : U.vertices 48=b := by
    rw [hu]
    exact ite_eq_right (by decide : ¬(48:Fin 49).val<47) |>.trans (ite_eq_right (by decide))
  have vSecond : V.vertices 48=a := by
    rw [hv]
    exact ite_eq_right (by decide : ¬(48:Fin 49).val<47) |>.trans (ite_eq_right (by decide))
  have absentA45 : ¬(relation G).Adj (R.vertices (index ((45:I)-d))) a :=
    fun e=>exceptional_slots.2.2.2.2.1 ((translateA 45).mpr (touches.mpr ((relation G).symmetric e)))
  have absentA46 : ¬(relation G).Adj (R.vertices (index ((46:I)-d))) a :=
    fun e=>exceptional_slots.2.2.2.2.2.1 ((translateA 46).mpr (touches.mpr ((relation G).symmetric e)))
  have absentB46 : ¬(relation G).Adj (R.vertices (index ((46:I)-d))) b :=
    fun e=>exceptional_slots.2.2.2.2.2.2 ((translateB 46).mpr (touches.mpr ((relation G).symmetric e)))
  simp only [nearGap,mem_insert,mem_singleton] at member
  rcases member with rfl|rfl|rfl
  · have p := (rim_degree G U avoid 44).2
    change (49≤deg G (U.vertices 43)+deg G (U.vertices 44) → _ ∧
      (relation G).Adj (U.vertices 44) (U.vertices 47)) at p
    rw [uAt44,uAt45,uFirst] at p
    change deg G (R.vertices (index ((44:I)-d)))+deg G (R.vertices (index ((45:I)-d)))≤48
    by_contra! h
    exact absentA45 (p h).2
  · have p := (rim_degree G U avoid 45).2
    change (49≤deg G (U.vertices 44)+deg G (U.vertices 45) → _ ∧
      (relation G).Adj (U.vertices 45) (U.vertices 48)) at p
    rw [uAt45,uAt46,uSecond] at p
    change deg G (R.vertices (index ((45:I)-d)))+deg G (R.vertices (index ((46:I)-d)))≤48
    by_contra! h
    exact absentB46 (p h).2
  have p := (rim_degree G V avoid 3).2
  change (49≤deg G (V.vertices 2)+deg G (V.vertices 3) →
    (relation G).Adj (V.vertices 2) (V.vertices 48) ∧ _) at p
  rw [vAt46,vAtZero,vSecond] at p
  change deg G (R.vertices (index ((46:I)-d)))+deg G (R.vertices (index ((0:I)-d)))≤48
  by_contra! h
  exact absentA46 (p h).1

private theorem high (G : Graph 49) (P : C13HamiltonianPredecessors.Two G)
    (best : TeamC48Swap.Maximal G P) (avoid : ¬G.ContainsCycle 48) (d : I)
    (aShape : shift (contacts G P.retained P.first) d=maximumIndependent)
    (bShape : shift (contacts G P.retained P.second) d=oppositeMax)
    (weight : TeamC48Swap.pairWeight G P.first P.second=47) :
    4*G.edgeCount≤2310 := by
  let R := P.retained
  let A := contacts G R P.first
  let B := contacts G R P.second
  let D (i : I) := rimDeg G R (i-d)
  have cap (i : I) : D (i+1)+D (i+2)≤49 := by
    dsimp only [D]
    rw [←translate_add,←translate_add]
    exact general G P avoid (i-d)
  have pay (i : I) (hi : i∈exchangeable maximumIndependent oppositeMax) :
      D (i+1)+D (i+2)≤47 := by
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

private def reverse {G : Graph 49} (P : C13HamiltonianPredecessors.Two G) :
    C13HamiltonianPredecessors.Two G :=
  ⟨P.retained,P.second,P.first,P.different.symm,(relation G).symmetric P.edge,
    P.freshSecond,P.freshFirst,by rw [Nat.add_comm];exact P.lower⟩

private theorem reversed_best {G : Graph 49} {P : C13HamiltonianPredecessors.Two G}
    (best : TeamC48Swap.Maximal G P) : TeamC48Swap.Maximal G (reverse P) := by
  intro Q
  have base := best Q
  unfold TeamC48Swap.pairWeight at base ⊢
  dsimp only [reverse]
  rw [Nat.add_comm ((relation G).degreeIn (List.finRange 49) P.second)]
  exact base

theorem base : TeamC48Hamiltonian.Base49 := by
  intro G _ dense hamiltonian
  by_contra avoid
  obtain ⟨P,best⟩ := TeamC48Swap.recruit_maximal G hamiltonian avoid dense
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
  have credit : TeamC48Swap.pairWeight G P.first P.second=A.card+B.card+2 :=
    weight_eq G P.retained P.first P.second P.different P.freshFirst P.freshSecond P.edge
  have w := P.lower
  change 49-3≤TeamC48Swap.pairWeight G P.first P.second at w
  by_cases small : A.card+B.card=44
  · have weight : TeamC48Swap.pairWeight G P.first P.second=46 := by omega
    have low := low_sum_cap (deg:=rimDeg G P.retained) ha hb ab ba small
      (general G P avoid) (fun i h=>by simpa only [weight] using cheap G P best i h)
    have edges := edge_sum G P.retained P.first P.second P.different P.freshFirst P.freshSecond
    rw [weight] at edges
    omega
  have weight : TeamC48Swap.pairWeight G P.first P.second=47 := by omega
  rcases normalize_high ha hb ab abs (by omega) with ⟨d,pa,pb⟩|⟨d,pb,pa⟩
  · have e := high G P best avoid d pa pb weight
    omega
  have wt : TeamC48Swap.pairWeight G (reverse P).first (reverse P).second=47 := by
    simpa only [TeamC48Swap.pairWeight,reverse,Nat.add_comm] using weight
  have e := high G (reverse P) (reversed_best best) avoid d pb pa wt
  omega

theorem exceptional_cap (G : RamseyC9.Graph 95)
    (absent : ¬ ExteriorBlockReduction.ContainsExact G 48) : G.edgeCount≤2210 :=
  TeamC48Hamiltonian.exceptional_cap base G absent

#print axioms base
#print axioms exceptional_cap

end Erdos556External.TeamC48Base
