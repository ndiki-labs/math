module

import all TeamC24InsertBounds

/-! Private Erdős #556 collaboration under Christian Hissibini.
Close the odd Hamiltonian boundary from the order-25 contact profiles. -/
namespace Erdos556External.TeamC24Base

open RamseyC12 C12RostaFrame C12ShortCircumference
open RamseyC9 (cycleStep)
open TeamC24PairCount TeamC24Contacts TeamC24Insert TeamC24InsertBounds
open Finset
open scoped BigOperators
set_option autoImplicit false

private theorem exceptional_slots :
    (0:I)∈maximumIndependent ∧ (1:I)∈oppositeMax ∧
    (19:I)∈oppositeMax ∧ (20:I)∈maximumIndependent ∧
    (21:I)∉maximumIndependent ∧ (22:I)∉maximumIndependent ∧
    (22:I)∉oppositeMax := by decide

private theorem translate_add (i j d : I) : (i-d)+j=(i+j)-d := by
  rw [sub_eq_add_neg,sub_eq_add_neg,add_right_comm]

private theorem placed (G : Graph 25) (R : Rim G 23) (d u : I) (a b : Fin 25)
    {W : Rim G 25} (hw : ∀ k,W.vertices k=labels G R (index (u-d)) a b k)
    (k : Fin 25) (h : k.val<23) :
    W.vertices k=R.vertices (index ((u+1+(k.val:I))-d)) := by
  rw [hw,interior_label G R (u-d) a b k h,translate_add,translate_add]

private theorem gaps (G : Graph 25) (P : C13HamiltonianPredecessors.Two G)
    (avoid : ¬G.ContainsCycle 24) (d : I)
    (aShape : shift (contacts G P.retained P.first) d=maximumIndependent)
    (bShape : shift (contacts G P.retained P.second) d=oppositeMax)
    (i : I) (member : i∈nearGap) :
    rimDeg G P.retained ((i+1)-d)+rimDeg G P.retained ((i+2)-d) ≤24 := by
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
  have before' : (19:I)-d∈contacts G R b := (translateB _).mp exceptional_slots.2.2.1
  have after' : ((19:I)-d)+1∈contacts G R a := by
    rw [translate_add,show (19:I)+1=20 by decide]
    exact (translateA _).mp exceptional_slots.2.2.2.1
  obtain ⟨V,hv⟩ := with_slot G R P.different.symm P.freshSecond P.freshFirst
    ((relation G).symmetric P.edge) before' after'
  have uAt34 := placed G R d 0 a b hu (19:Fin 25) (by decide)
  have uAt35 := placed G R d 0 a b hu (20:Fin 25) (by decide)
  have uAt36 := placed G R d 0 a b hu (21:Fin 25) (by decide)
  have vAt36 := placed G R d 19 b a hv (2:Fin 25) (by decide)
  have vAtZero := placed G R d 19 b a hv (3:Fin 25) (by decide)
  change U.vertices 19=R.vertices (index ((20:I)-d)) at uAt34
  change U.vertices 20=R.vertices (index ((21:I)-d)) at uAt35
  change U.vertices 21=R.vertices (index ((22:I)-d)) at uAt36
  change V.vertices 2=R.vertices (index ((22:I)-d)) at vAt36
  change V.vertices 3=R.vertices (index ((0:I)-d)) at vAtZero
  have uFirst : U.vertices 23=a := by
    rw [hu]
    exact ite_eq_right (by decide : ¬(23:Fin 25).val<23) |>.trans (ite_eq_left rfl)
  have uSecond : U.vertices 24=b := by
    rw [hu]
    exact ite_eq_right (by decide : ¬(24:Fin 25).val<23) |>.trans (ite_eq_right (by decide))
  have vSecond : V.vertices 24=a := by
    rw [hv]
    exact ite_eq_right (by decide : ¬(24:Fin 25).val<23) |>.trans (ite_eq_right (by decide))
  have absentA35 : ¬(relation G).Adj (R.vertices (index ((21:I)-d))) a :=
    fun e=>exceptional_slots.2.2.2.2.1 ((translateA 21).mpr (touches.mpr ((relation G).symmetric e)))
  have absentA36 : ¬(relation G).Adj (R.vertices (index ((22:I)-d))) a :=
    fun e=>exceptional_slots.2.2.2.2.2.1 ((translateA 22).mpr (touches.mpr ((relation G).symmetric e)))
  have absentB36 : ¬(relation G).Adj (R.vertices (index ((22:I)-d))) b :=
    fun e=>exceptional_slots.2.2.2.2.2.2 ((translateB 22).mpr (touches.mpr ((relation G).symmetric e)))
  simp only [nearGap,mem_insert,mem_singleton] at member
  rcases member with rfl|rfl|rfl
  · have p := (rim_degree G U avoid 20).2
    change (25≤deg G (U.vertices 19)+deg G (U.vertices 20) → _ ∧
      (relation G).Adj (U.vertices 20) (U.vertices 23)) at p
    rw [uAt34,uAt35,uFirst] at p
    change deg G (R.vertices (index ((20:I)-d)))+deg G (R.vertices (index ((21:I)-d)))≤24
    by_contra! h
    exact absentA35 (p h).2
  · have p := (rim_degree G U avoid 21).2
    change (25≤deg G (U.vertices 20)+deg G (U.vertices 21) → _ ∧
      (relation G).Adj (U.vertices 21) (U.vertices 24)) at p
    rw [uAt35,uAt36,uSecond] at p
    change deg G (R.vertices (index ((21:I)-d)))+deg G (R.vertices (index ((22:I)-d)))≤24
    by_contra! h
    exact absentB36 (p h).2
  have p := (rim_degree G V avoid 3).2
  change (25≤deg G (V.vertices 2)+deg G (V.vertices 3) →
    (relation G).Adj (V.vertices 2) (V.vertices 24) ∧ _) at p
  rw [vAt36,vAtZero,vSecond] at p
  change deg G (R.vertices (index ((22:I)-d)))+deg G (R.vertices (index ((0:I)-d)))≤24
  by_contra! h
  exact absentA36 (p h).1

private theorem high (G : Graph 25) (P : C13HamiltonianPredecessors.Two G)
    (best : TeamC24Swap.Maximal G P) (avoid : ¬G.ContainsCycle 24) (d : I)
    (aShape : shift (contacts G P.retained P.first) d=maximumIndependent)
    (bShape : shift (contacts G P.retained P.second) d=oppositeMax)
    (weight : TeamC24Swap.pairWeight G P.first P.second=23) :
    4*G.edgeCount≤582 := by
  let R := P.retained
  let A := contacts G R P.first
  let B := contacts G R P.second
  let D (i : I) := rimDeg G R (i-d)
  have cap (i : I) : D (i+1)+D (i+2)≤25 := by
    dsimp only [D]
    rw [←translate_add,←translate_add]
    exact general G P avoid (i-d)
  have pay (i : I) (hi : i∈exchangeable maximumIndependent oppositeMax) :
      D (i+1)+D (i+2)≤23 := by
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

private def reverse {G : Graph 25} (P : C13HamiltonianPredecessors.Two G) :
    C13HamiltonianPredecessors.Two G :=
  ⟨P.retained,P.second,P.first,P.different.symm,(relation G).symmetric P.edge,
    P.freshSecond,P.freshFirst,by rw [Nat.add_comm];exact P.lower⟩

private theorem reversed_best {G : Graph 25} {P : C13HamiltonianPredecessors.Two G}
    (best : TeamC24Swap.Maximal G P) : TeamC24Swap.Maximal G (reverse P) := by
  intro Q
  have base := best Q
  unfold TeamC24Swap.pairWeight at base ⊢
  dsimp only [reverse]
  rw [Nat.add_comm ((relation G).degreeIn (List.finRange 25) P.second)]
  exact base

theorem base : TeamC24Hamiltonian.Base25 := by
  intro G _ dense hamiltonian
  by_contra avoid
  obtain ⟨P,best⟩ := TeamC24Swap.recruit_maximal G hamiltonian avoid dense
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
  have credit : TeamC24Swap.pairWeight G P.first P.second=A.card+B.card+2 :=
    weight_eq G P.retained P.first P.second P.different P.freshFirst P.freshSecond P.edge
  have w := P.lower
  change 25-3≤TeamC24Swap.pairWeight G P.first P.second at w
  by_cases small : A.card+B.card=20
  · have weight : TeamC24Swap.pairWeight G P.first P.second=22 := by omega
    have low := low_sum_cap (deg:=rimDeg G P.retained) ha hb ab ba small
      (general G P avoid) (fun i h=>by simpa only [weight] using cheap G P best i h)
    have edges := edge_sum G P.retained P.first P.second P.different P.freshFirst P.freshSecond
    rw [weight] at edges
    omega
  have weight : TeamC24Swap.pairWeight G P.first P.second=23 := by omega
  rcases normalize_high ha hb ab abs (by omega) with ⟨d,pa,pb⟩|⟨d,pb,pa⟩
  · have e := high G P best avoid d pa pb weight
    omega
  have wt : TeamC24Swap.pairWeight G (reverse P).first (reverse P).second=23 := by
    simpa only [TeamC24Swap.pairWeight,reverse,Nat.add_comm] using weight
  have e := high G (reverse P) (reversed_best best) avoid d pb pa wt
  omega

#print axioms base
end Erdos556External.TeamC24Base
