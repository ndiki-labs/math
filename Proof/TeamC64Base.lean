module

import all TeamC64InsertBounds

/-! Private Erdős #556 collaboration under Christian Hissibini.
Close the odd Hamiltonian boundary from the order-65 contact profiles. -/
namespace Erdos556External.TeamC64Base

open RamseyC12 C12RostaFrame C12ShortCircumference
open RamseyC9 (cycleStep)
open TeamC64PairCount TeamC64Contacts TeamC64Insert TeamC64InsertBounds
open Finset
open scoped BigOperators
set_option autoImplicit false

private theorem exceptional_slots :
    (0:I)∈maximumIndependent ∧ (1:I)∈oppositeMax ∧
    (59:I)∈oppositeMax ∧ (60:I)∈maximumIndependent ∧
    (61:I)∉maximumIndependent ∧ (62:I)∉maximumIndependent ∧
    (62:I)∉oppositeMax := by decide

private theorem translate_add (i j d : I) : (i-d)+j=(i+j)-d := by
  rw [sub_eq_add_neg,sub_eq_add_neg,add_right_comm]

private theorem placed (G : Graph 65) (R : Rim G 63) (d u : I) (a b : Fin 65)
    {W : Rim G 65} (hw : ∀ k,W.vertices k=labels G R (index (u-d)) a b k)
    (k : Fin 65) (h : k.val<63) :
    W.vertices k=R.vertices (index ((u+1+(k.val:I))-d)) := by
  rw [hw,interior_label G R (u-d) a b k h,translate_add,translate_add]

private theorem gaps (G : Graph 65) (P : C13HamiltonianPredecessors.Two G)
    (avoid : ¬G.ContainsCycle 64) (d : I)
    (aShape : shift (contacts G P.retained P.first) d=maximumIndependent)
    (bShape : shift (contacts G P.retained P.second) d=oppositeMax)
    (i : I) (member : i∈nearGap) :
    rimDeg G P.retained ((i+1)-d)+rimDeg G P.retained ((i+2)-d) ≤64 := by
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
  have before' : (59:I)-d∈contacts G R b := (translateB _).mp exceptional_slots.2.2.1
  have after' : ((59:I)-d)+1∈contacts G R a := by
    rw [translate_add,show (59:I)+1=60 by decide]
    exact (translateA _).mp exceptional_slots.2.2.2.1
  obtain ⟨V,hv⟩ := with_slot G R P.different.symm P.freshSecond P.freshFirst
    ((relation G).symmetric P.edge) before' after'
  have u67 := placed G R d 0 a b hu (59:Fin 65) (by decide)
  have u68 := placed G R d 0 a b hu (60:Fin 65) (by decide)
  have u69 := placed G R d 0 a b hu (61:Fin 65) (by decide)
  have v2 := placed G R d 59 b a hv (2:Fin 65) (by decide)
  have v3 := placed G R d 59 b a hv (3:Fin 65) (by decide)
  change U.vertices 59=R.vertices (index ((60:I)-d)) at u67
  change U.vertices 60=R.vertices (index ((61:I)-d)) at u68
  change U.vertices 61=R.vertices (index ((62:I)-d)) at u69
  change V.vertices 2=R.vertices (index ((62:I)-d)) at v2
  change V.vertices 3=R.vertices (index ((0:I)-d)) at v3
  have u71 : U.vertices 63=a := by
    rw [hu]
    exact ite_eq_right (by decide : ¬(63:Fin 65).val<63) |>.trans (ite_eq_left rfl)
  have u72 : U.vertices 64=b := by
    rw [hu]
    exact ite_eq_right (by decide : ¬(64:Fin 65).val<63) |>.trans (ite_eq_right (by decide))
  have v72 : V.vertices 64=a := by
    rw [hv]
    exact ite_eq_right (by decide : ¬(64:Fin 65).val<63) |>.trans (ite_eq_right (by decide))
  have absentA69 : ¬(relation G).Adj (R.vertices (index ((61:I)-d))) a :=
    fun e=>exceptional_slots.2.2.2.2.1 ((translateA 61).mpr (touches.mpr ((relation G).symmetric e)))
  have absentA70 : ¬(relation G).Adj (R.vertices (index ((62:I)-d))) a :=
    fun e=>exceptional_slots.2.2.2.2.2.1 ((translateA 62).mpr (touches.mpr ((relation G).symmetric e)))
  have absentB70 : ¬(relation G).Adj (R.vertices (index ((62:I)-d))) b :=
    fun e=>exceptional_slots.2.2.2.2.2.2 ((translateB 62).mpr (touches.mpr ((relation G).symmetric e)))
  simp only [nearGap,mem_insert,mem_singleton] at member
  rcases member with rfl|rfl|rfl
  · have p := (rim_degree G U avoid 60).2
    change (65≤deg G (U.vertices 59)+deg G (U.vertices 60) → _ ∧
      (relation G).Adj (U.vertices 60) (U.vertices 63)) at p
    rw [u67,u68,u71] at p
    change deg G (R.vertices (index ((60:I)-d)))+deg G (R.vertices (index ((61:I)-d)))≤64
    by_contra! h
    exact absentA69 (p h).2
  · have p := (rim_degree G U avoid 61).2
    change (65≤deg G (U.vertices 60)+deg G (U.vertices 61) → _ ∧
      (relation G).Adj (U.vertices 61) (U.vertices 64)) at p
    rw [u68,u69,u72] at p
    change deg G (R.vertices (index ((61:I)-d)))+deg G (R.vertices (index ((62:I)-d)))≤64
    by_contra! h
    exact absentB70 (p h).2
  have p := (rim_degree G V avoid 3).2
  change (65≤deg G (V.vertices 2)+deg G (V.vertices 3) →
    (relation G).Adj (V.vertices 2) (V.vertices 64) ∧ _) at p
  rw [v2,v3,v72] at p
  change deg G (R.vertices (index ((62:I)-d)))+deg G (R.vertices (index ((0:I)-d)))≤64
  by_contra! h
  exact absentA70 (p h).1

private theorem high (G : Graph 65) (P : C13HamiltonianPredecessors.Two G)
    (best : TeamC64Swap.Maximal G P) (avoid : ¬G.ContainsCycle 64) (d : I)
    (aShape : shift (contacts G P.retained P.first) d=maximumIndependent)
    (bShape : shift (contacts G P.retained P.second) d=oppositeMax)
    (weight : TeamC64Swap.pairWeight G P.first P.second=63) :
    4*G.edgeCount≤4102 := by
  let R := P.retained
  let A := contacts G R P.first
  let B := contacts G R P.second
  let D (i : I) := rimDeg G R (i-d)
  have cap (i : I) : D (i+1)+D (i+2)≤65 := by
    dsimp only [D]
    rw [←translate_add,←translate_add]
    exact general G P avoid (i-d)
  have pay (i : I) (hi : i∈exchangeable maximumIndependent oppositeMax) :
      D (i+1)+D (i+2)≤63 := by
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

private def reverse {G : Graph 65} (P : C13HamiltonianPredecessors.Two G) :
    C13HamiltonianPredecessors.Two G :=
  ⟨P.retained,P.second,P.first,P.different.symm,(relation G).symmetric P.edge,
    P.freshSecond,P.freshFirst,by rw [Nat.add_comm];exact P.lower⟩

private theorem reversed_best {G : Graph 65} {P : C13HamiltonianPredecessors.Two G}
    (best : TeamC64Swap.Maximal G P) : TeamC64Swap.Maximal G (reverse P) := by
  intro Q
  have base := best Q
  unfold TeamC64Swap.pairWeight at base ⊢
  dsimp only [reverse]
  rw [Nat.add_comm ((relation G).degreeIn (List.finRange 65) P.second)]
  exact base

theorem base : TeamC64Hamiltonian.Base65 := by
  intro G _ dense hamiltonian
  by_contra avoid
  obtain ⟨P,best⟩ := TeamC64Swap.recruit_maximal G hamiltonian avoid dense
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
  have credit : TeamC64Swap.pairWeight G P.first P.second=A.card+B.card+2 :=
    weight_eq G P.retained P.first P.second P.different P.freshFirst P.freshSecond P.edge
  have w := P.lower
  change 65-3≤TeamC64Swap.pairWeight G P.first P.second at w
  by_cases small : A.card+B.card=60
  · have weight : TeamC64Swap.pairWeight G P.first P.second=62 := by omega
    have low := low_sum_cap (deg:=rimDeg G P.retained) ha hb ab ba small
      (general G P avoid) (fun i h=>by simpa only [weight] using cheap G P best i h)
    have edges := edge_sum G P.retained P.first P.second P.different P.freshFirst P.freshSecond
    rw [weight] at edges
    omega
  have weight : TeamC64Swap.pairWeight G P.first P.second=63 := by omega
  rcases normalize_high ha hb ab abs (by omega) with ⟨d,pa,pb⟩|⟨d,pb,pa⟩
  · have e := high G P best avoid d pa pb weight
    omega
  have wt : TeamC64Swap.pairWeight G (reverse P).first (reverse P).second=63 := by
    simpa only [TeamC64Swap.pairWeight,reverse,Nat.add_comm] using weight
  have e := high G (reverse P) (reversed_best best) avoid d pb pa wt
  omega

theorem exceptional_cap (G : RamseyC9.Graph 127)
    (absent : ¬ ExteriorBlockReduction.ContainsExact G 64) : G.edgeCount≤3970 :=
  TeamC64Hamiltonian.exceptional_cap base G absent

#print axioms base
#print axioms exceptional_cap

end Erdos556External.TeamC64Base
