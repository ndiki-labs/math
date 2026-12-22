module

import all OddHFSInduction
import all OddHFSSwap
import all OddHFSGeneralBound
import all NearQuarterPureContacts

/-! Private Erdős #556 collaboration under Christian Hissibini.
Complete the order-126 and order-128 Hamiltonian boundaries. -/
namespace Erdos556External.OddHFSEvenBoundary

open RamseyC12 C12RostaFrame C12ShortCircumference
open RamseyC9 (cycleStep)
open NearQuarterRimContacts NearQuarterLowPair
open Finset
set_option autoImplicit false
set_option maxHeartbeats 500000

variable {m : Nat} [NeZero m]

private theorem contact_count (G : Graph (m+2)) (R : Rim G m) (x : Fin (m+2)) :
    (OddHFSMaxContact.contacts G R x).card=(contacts G R x).card := by
  rw [corresponding,card_map]
  rfl

private theorem step_of_index (i : ZMod m) (k : Nat) :
    cycleStep (index (rim:=m) i) k=index (i+(k : ZMod m)) := index_step i k

theorem even (G : Graph (m+2)) (room : 38≤m) (parity : m%2=0)
    (odd : ¬(relation G).Bipartite) (dense : (m+1)*(m+1)+4<4*G.edgeCount)
    (hamiltonian : G.ContainsCycle (m+2)) : G.ContainsCycle (m+1) := by
  classical
  by_contra avoid
  have highDensity : (m+2-1)*(m+2-1)+4<4*G.edgeCount := by
    rwa [show m+2-1=m+1 by omega]
  have noPred : ¬G.ContainsCycle (m+2-1) := by rwa [show m+2-1=m+1 by omega]
  obtain ⟨P,best⟩ := OddHFSSwap.recruit_maximal G (by omega) hamiltonian noPred highDensity
  let R : Rim G m := P.retained
  let a := P.first
  let b := P.second
  have diff : a≠b := P.different
  have ao : a∉Set.range R.vertices := P.freshFirst
  have bo : b∉Set.range R.vertices := P.freshSecond
  have ab : (relation G).Adj a b := P.edge
  let A := contacts G R a
  let B := contacts G R b
  have payment := weight_eq G R a b diff ao bo ab
  change deg G a+deg G b=A.card+B.card+2 at payment
  have lower := P.lower
  change m+2-3≤deg G a+deg G b at lower
  have aCap := card_independent (separated (by omega : 3≤m) G R a ao avoid)
  have bCap := card_independent (separated (by omega : 3≤m) G R b bo avoid)
  change 2*A.card≤m at aCap
  change 2*B.card≤m at bCap
  by_cases low : deg G a+deg G b=m-1
  · have mass : (m+2)-5≤(OddHFSMaxContact.contacts G P.retained P.first).card+
        (OddHFSMaxContact.contacts G P.retained P.second).card := by
      change (m+2)-5≤(OddHFSMaxContact.contacts G R a).card+
        (OddHFSMaxContact.contacts G R b).card
      rw [contact_count,contact_count]
      change (m+2)-5≤A.card+B.card
      omega
    have uniform (i : ZMod m) : rimDeg G R (i+1)+rimDeg G R (i+2)≤m+2 := by
      have amount := OddHFSGeneralBound.general G P (by omega) noPred mass (index (rim:=m) (i+1))
      change rimDeg G R (i+1)+deg G (R.vertices (cycleStep (index (rim:=m) (i+1)) 1))≤m+2 at amount
      rw [step_of_index, Nat.cast_one,add_assoc,one_add_one_eq_two] at amount
      exact amount
    have cheap (i : ZMod m) (exchange : i∈exchangeable A B) :
        rimDeg G R (i+1)+rimDeg G R (i+2)≤m-1 := by
      have finish (u v : Fin (m+2)) (d : u≠v)
          (uo : u∉Set.range R.vertices) (vo : v∉Set.range R.vertices)
          (uv : (relation G).Adj u v)
          (left : i∈contacts G R u) (right : i∈shift (contacts G R v) (-3)) :
          rimDeg G R (i+1)+rimDeg G R (i+2)≤m-1 := by
        have last : (relation G).Adj v (R.vertices (cycleStep (index (rim:=m) i) 3)) := by
          rw [step_of_index,show (↑(3:Nat):ZMod m)=3 by norm_cast]
          apply touches.mp
          simpa only [sub_neg_eq_add] using shifted.mp right
        have cap := OddHFSSwap.maximal_swap G P (by omega) best (index (rim:=m) i) u v d uo vo uv
          ((relation G).symmetric ((touches (G:=G) (R:=R)).mp left)) last
        change deg G (R.vertices (cycleStep (index (rim:=m) i) 1))+
          deg G (R.vertices (cycleStep (index (rim:=m) i) 2))≤deg G a+deg G b at cap
        rw [step_of_index,step_of_index,Nat.cast_one,show (↑(2:Nat):ZMod m)=2 by norm_cast,low] at cap
        exact cap
      rw [exchangeable,mem_union,mem_inter,mem_inter] at exchange
      rcases exchange with pair|pair
      · exact finish a b diff ao bo ab pair.1 pair.2
      exact finish b a diff.symm bo ao ((relation G).symmetric ab) pair.1 pair.2
    exact low_pair room G R a b diff ao bo ab avoid low uniform cheap dense
  by_cases maxA : 2*A.card=m
  · apply odd (OddHFSMaxContact.bipartite G R rfl (by omega) a b diff ao bo ab avoid ?_ ?_)
    · rw [contact_count]
      exact maxA
    rw [contact_count,contact_count]
    change A.card≤B.card+2
    omega
  by_cases maxB : 2*B.card=m
  · apply odd (OddHFSMaxContact.bipartite G R rfl (by omega) b a diff.symm bo ao
      ((relation G).symmetric ab) avoid ?_ ?_)
    · rw [contact_count]
      exact maxB
    rw [contact_count,contact_count]
    change B.card≤A.card+2
    omega
  have oneA : 2*(contacts G R a).card+2=m := by change 2*A.card+2=m;omega
  have oneB : 2*(contacts G R b).card+2=m := by change 2*B.card+2=m;omega
  exact odd (NearQuarterPureContacts.bipartite (by omega) G R a b diff ao bo ab avoid oneA oneB)

theorem boundary125 : OddHFSInduction.Boundary 60 := by
  intro G odd dense h
  exact even (m:=124) G (by decide) (by decide) odd dense h

theorem boundary127 : OddHFSInduction.Boundary 61 := by
  intro G odd dense h
  exact even (m:=126) G (by decide) (by decide) odd dense h

theorem target125 : NearQuarterCycleDescent.HamiltonianInput 125 :=
  OddHFSInduction.target125 boundary125

theorem target127 : NearQuarterCycleDescent.HamiltonianInput 127 :=
  OddHFSInduction.target127 boundary127

#print axioms boundary125
#print axioms boundary127
#print axioms target125
#print axioms target127
end Erdos556External.OddHFSEvenBoundary
