module
public meta import Lean.PrivateName
import all Odd36SixDetourMixedRoutes
import all Odd39SixDetour

namespace Erdos556External.Odd36SixDetourMixedProfile
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
open Odd36SixDetourMixedOrders Odd36SixDetourMixedRoutes
open scoped Classical BigOperators
set_option autoImplicit false
universe u

macro "oldMixedSixSum%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Odd39SixDetour
    `Erdos556External.Odd39SixDetour.sum_seven))

private theorem sum_nine (f : Fin 9 → Nat) : (∑ j,f j)=f 0+f 1+f 2+f 3+f 4+f 5+f 6+f 7+f 8 := by
  have stock : (Finset.univ : Finset (Fin 9))={0,1,2,3,4,5,6,7,8} := by decide +kernel
  rw [stock,Finset.sum_insert (by decide : (0 : Fin 9)∉({1,2,3,4,5,6,7,8} : Finset (Fin 9))),
    Finset.sum_insert (by decide : (1 : Fin 9)∉({2,3,4,5,6,7,8} : Finset (Fin 9))),
    Finset.sum_insert (by decide : (2 : Fin 9)∉({3,4,5,6,7,8} : Finset (Fin 9))),
    Finset.sum_insert (by decide : (3 : Fin 9)∉({4,5,6,7,8} : Finset (Fin 9))),
    Finset.sum_insert (by decide : (4 : Fin 9)∉({5,6,7,8} : Finset (Fin 9))),
    Finset.sum_insert (by decide : (5 : Fin 9)∉({6,7,8} : Finset (Fin 9))),
    Finset.sum_insert (by decide : (6 : Fin 9)∉({7,8} : Finset (Fin 9))),
    Finset.sum_insert (by decide : (7 : Fin 9)∉({8} : Finset (Fin 9))), Finset.sum_singleton]
  omega

noncomputable def mask {V : Type u} (G : SimpleGraph V) (Q : Path G.Adj 7) (c : V) : Finset (Fin 9) :=
  (Finset.univ : Finset (Fin 9)).filter
    (fun i=>G.Adj (coreLabel Q c (code i).1) (coreLabel Q c (code i).2))

theorem masks {V : Type u} (G : SimpleGraph V) (Q : Path G.Adj 7) (b c : V)
    (oneThree : ¬G.Adj (Q.vertex 1) (Q.vertex 3)) (oneFive : ¬G.Adj (Q.vertex 1) (Q.vertex 5))
    (c0 : G.Adj c (Q.vertex 0)) (c2 : G.Adj c (Q.vertex 2))
    (noC1 : ¬G.Adj c (Q.vertex 1)) (noC3 : ¬G.Adj c (Q.vertex 3))
    (bCap : contacts Q b≤4) (cCap : contacts Q c≤3)
    (heavy : 15<contacts Q b+contacts Q c+contacts Q (Q.vertex 1)+contacts Q (Q.vertex 2)) :
    6≤(mask G Q c).card ∧ ((mask G Q c).filter (fun i : Fin 9 => 6 ≤ i.val)).card≤1 := by
  classical
  let ct (x : V) (i : Fin 7) : Nat := if G.Adj x (Q.vertex i) then 1 else 0
  have count (x : V) : contacts Q x = ct x 0+ct x 1+ct x 2+ct x 3+ct x 4+ct x 5+ct x 6 := by
    have eq : contacts Q x = ∑ i,ct x i := by
      unfold contacts
      rw [Fintype.card_subtype,Finset.card_filter]
    rw [eq,oldMixedSixSum%]
  have one : contacts Q (Q.vertex 1)=2+ct (Q.vertex 1) 4+ct (Q.vertex 1) 6 := by
    rw [count]
    have e0 : G.Adj (Q.vertex 1) (Q.vertex 0) := (Q.step 0).symm
    have e1 : ¬ G.Adj (Q.vertex 1) (Q.vertex 1) := G.loopless.irrefl _
    have e2 : G.Adj (Q.vertex 1) (Q.vertex 2) := Q.step 1
    simp only [ct,e0,e1,e2,oneThree,oneFive,ite_true,ite_false,Nat.add_zero]
  have two : contacts Q (Q.vertex 2)=2+ct (Q.vertex 2) 0+ct (Q.vertex 2) 4+
      ct (Q.vertex 2) 5+ct (Q.vertex 2) 6 := by
    rw [count]
    have e1 : G.Adj (Q.vertex 2) (Q.vertex 1) := (Q.step 1).symm
    have e2 : ¬ G.Adj (Q.vertex 2) (Q.vertex 2) := G.loopless.irrefl _
    have e3 : G.Adj (Q.vertex 2) (Q.vertex 3) := Q.step 2
    simp only [ct,e1,e2,e3,ite_true,ite_false,Nat.add_zero]
    omega
  have cDegree : contacts Q c=2+ct c 4+ct c 5+ct c 6 := by
    rw [count]
    simp only [ct,c0,noC1,c2,noC3,ite_true,ite_false,Nat.add_zero]
  have profile : (mask G Q c).card=ct (Q.vertex 1) 4+ct (Q.vertex 1) 6+
      ct (Q.vertex 2) 0+ct (Q.vertex 2) 4+ct (Q.vertex 2) 5+ct (Q.vertex 2) 6+
      ct c 4+ct c 5+ct c 6 := by
    rw [mask,Finset.card_filter,sum_nine]
    rfl
  have extra : ((mask G Q c).filter (fun i : Fin 9 => 6 ≤ i.val)).card=ct c 4+ct c 5+ct c 6 := by
    rw [mask,Finset.filter_filter,Finset.card_filter,sum_nine]
    simp only [show ¬6≤(0 : Fin 9).val by decide,show ¬6≤(1 : Fin 9).val by decide,
      show ¬6≤(2 : Fin 9).val by decide,show ¬6≤(3 : Fin 9).val by decide,
      show ¬6≤(4 : Fin 9).val by decide,show ¬6≤(5 : Fin 9).val by decide,
      show 6≤(6 : Fin 9).val by decide,show 6≤(7 : Fin 9).val by decide,
      show 6≤(8 : Fin 9).val by decide,and_false,and_true,
      ite_false,zero_add]
    rfl
  constructor <;> omega

#print axioms masks
end Erdos556External.Odd36SixDetourMixedProfile
