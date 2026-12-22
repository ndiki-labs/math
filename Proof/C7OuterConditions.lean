module
import all C7OuterPressure
namespace Erdos556External.C7OuterConditions
open RamseyC9 ExteriorBlockReduction C7CorePeel C7CoreSides C7CoreContacts C7CorePaths C7CoreTransfer
open C7CoreExclusion C7CoreExpand C7CoreSecond C7OuterGrid C7OuterCross C7OuterSeparate C7NoGift C7OuterGift
open C7OuterLedger C7OuterStructure C7OuterBudget C7OuterNumeric C7OuterProfile C7OuterPair C7OuterCharge
open C7TenFinish C7OuterPressure
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 26000
open scoped Classical
variable {G : Graph 25} {A B : Finset (Fin 25)}

theorem conditions (w : Reserves G A B) (free : ¬ContainsExact G 7) (dense : 100≤G.edgeCount) :
    Conditions G (grow G A B) (grow G B A) := by
  refine ⟨?_,?_,?_⟩
  · intro x h a ha b hb xa xb
    exact w.exclusive x (C7OuterPressure.outside h) a ha b hb (G.symmetric xa) (G.symmetric xb)
  · intro low x hx y hy heavy hit
    exact forced w free dense low hx hy heavy hit
  intro l r S size subset heavy clique
  let f : Fin 4 ↪ Fin 25 := (Finset.equivFinOfCardEq size).symm.toEmbedding.trans
    ⟨Subtype.val,Subtype.val_injective⟩
  have inS (i : Fin 4) : f i∈S := ((Finset.equivFinOfCardEq size).symm i).property
  have out (i : Fin 4) := subset (inS i)
  have edge (i j : Fin 4) (ne : i≠j) : G.Adj (f i) (f j) :=
    clique _ (inS i) _ (inS j) (fun e=>ne (f.injective e))
  have diff (i j : Fin 4) (ne : i≠j) : f i≠f j := fun e=>ne (f.injective e)
  obtain ⟨x,hx,xs,_⟩ := contact (G:=G) (A:=grow G B A) (x:=f 0) (heavy _ (inS 0)) (f 0)
  obtain ⟨y,hy,yt,yx⟩ := contact (G:=G) (A:=grow G B A) (x:=f 1) (heavy _ (inS 1)) x
  have bound := (Finset.card_le_card (show plus G A B ⊆ grow G A B from base)).trans w.small
  obtain ⟨room,h⟩ := paid w.base bound free (C7OuterPressure.outside (out 0)) (C7OuterPressure.outside (out 1))
    (edge 0 1 (by decide)) hx hy yx.symm xs yt
  have distinct : [f 0,f 1,f 2,f 3].Nodup := (show ([0,1,2,3] : List (Fin 4)).Nodup by decide).map f.injective
  have dis := no_short w free (out 0) (out 1) (out 2) (out 3) distinct
    (edge 0 2 (by decide)) (edge 2 3 (by decide)) (edge 3 1 (by decide)) hx hy yx.symm xs yt
  apply budget_fail w free dense room
  rw [need,ite_eq_right (by omega)]
  exact second h dis

#print axioms conditions
end Erdos556External.C7OuterConditions
