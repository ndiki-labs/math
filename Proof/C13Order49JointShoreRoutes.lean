module
import all C13Order49ImprovedShore
import all C13OppositeThresholdRoutes
import all C13Order47OppositeCharge

/-! Recruit the two retained shores for the order-49 joint attachment
bound, with the manuscript's asymmetric helper margins. -/
namespace Erdos556External.C13Order49JointShoreRoutes

open RamseyC9 C13BipartiteDefects C13BipartiteThreePath
open C13OddRimOppositeContacts (Opposite)
open C13TerminalMarking (retained weak retained_card bills)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

abbrev Same {n : Nat} (G : Graph n) (U : Finset (Fin n)) : Prop :=
  ∀ x∈U,∀ y∈U,x≠y → ∀ l,4≤l → l≤10 → l%2=0 → Nonempty (G.SimplePath l x y)

def rightThreshold (d f g : Nat) : Nat := max (d/(f+1)+2) (g+2)

abbrev Ready (a b d f g : Nat) : Prop :=
  d/(f+1)+6≤a ∧ d/(g+1)+6≤b ∧ 2*f+6≤b ∧ 2*g+5≤a

private theorem helper_count {n : Nat} (G : Graph n) (part : Fin n→Bool) (c : Bool)
    (f d : Nat) (bill : (∑ v∈side part c,(defects G part c v).card)≤d) :
    (side part c).card-d/(f+1)≤((side part c).filter (fun v=>(defects G part c v).card≤f)).card := by
  classical
  let A := side part c
  let U := A.filter (fun v=>(defects G part c v).card≤f)
  let D := A\U
  have upper (v : Fin n) (hv : v∈D) : f+1≤(defects G part c v).card := by
    obtain ⟨atA,outside⟩ := Finset.mem_sdiff.mp hv
    by_contra! low
    exact outside (Finset.mem_filter.mpr ⟨atA,by omega⟩)
  have paid := Finset.sum_le_sum upper
  rw [Finset.sum_const,Nat.nsmul_eq_mul] at paid
  have invoice := (paid.trans (Finset.sum_le_sum_of_subset (f:=fun v=>(defects G part c v).card)
    (Finset.sdiff_subset : D⊆A))).trans bill
  have cap : D.card≤d/(f+1) := (Nat.le_div_iff_mul_le (by omega)).mpr invoice
  have sizes := Finset.card_sdiff_of_subset (Finset.filter_subset _ _ : U⊆A)
  change D.card=A.card-U.card at sizes
  have uBound : U.card≤A.card := Finset.card_le_card (Finset.filter_subset _ _)
  change A.card-d/(f+1)≤U.card
  omega

private theorem same_from_helper {n : Nat} (G : Graph n) (part : Fin n→Bool) (c : Bool)
    (A U : Finset (Fin n)) (aSide : A⊆side part c) (uSide : U⊆side part c)
    (f : Nat) (margin : 2*f+5≤(side part (!c)).card)
    (stock : 6≤A.card) (short : ∀ v∈A,(defects G part c v).card≤f)
    (ends : ∀ v∈U,f+2≤G.degreeIn (sideList part (!c)) v) : Same G U := by
  classical
  intro x hx y hy ne l lower upper even
  let P := (A.erase x).erase y
  let j := l/2-1
  have room : j≤P.card := by
    have once := (lateShoreErase% Erdos556External.C13TerminalShoreRoutes.erase_cost) A x
    have twice := (lateShoreErase% Erdos556External.C13TerminalShoreRoutes.erase_cost) (A.erase x) y
    change _≤P.card+1 at twice
    dsimp [j]
    omega
  have inside (v : Fin n) (hv : v∈P) : v∈A ∧ v≠x ∧ v≠y := by
    obtain ⟨ny,h⟩ := Finset.mem_erase.mp hv
    obtain ⟨nx,atA⟩ := Finset.mem_erase.mp h
    exact ⟨atA,nx,ny⟩
  have deg (v : Fin n) (hv : v∈P) :
      (side part (!c)).card≤G.degreeIn (sideList part (!c)) v+f := by
    have small := short v (inside v hv).1
    have exact := (lateShoreRow% Erdos556External.C13BipartiteDefects.row_total) G part c v
    omega
  have hi : j+1≤5 := by dsimp [j];omega
  have xEnd := ends x hx
  have yEnd := ends y hy
  rw [show l=2*(j+1) by dsimp [j];omega]
  exact C13TerminalEvenRoutes.from_shore_pool G part c j (by dsimp [j];omega) x y
    (uSide hx) (uSide hy) ne P room (fun v hv=>aSide (inside v hv).1)
    (fun v hv=>(inside v hv).2)
    (fun v hv=>by have := deg v hv;omega)
    (fun v hv=>by have := deg v hv;omega)
    (fun u hu v hv=>by have := deg u hu;have := deg v hv;omega)

private theorem across_helper {n : Nat} (G : Graph n) (part : Fin n→Bool) (c : Bool)
    (A U V : Finset (Fin n)) (aSide : A⊆side part c)
    (uSide : U⊆side part c) (vSide : V⊆side part (!c))
    (f : Nat) (margin : 2*f+6≤(side part (!c)).card) (stock : 6≤A.card)
    (loss : ∀ x∈A,(defects G part c x).card≤f)
    (left : ∀ x∈U,f+3≤G.degreeIn (sideList part (!c)) x)
    (right : ∀ y∈V,(side part c).card-A.card+2≤G.degreeIn (sideList part c) y) :
    Opposite G U V := by
  classical
  intro x hx y hy l lo hi odd
  let Y := neighbors G part (!c) y
  have ySide : Y⊆side part c := by
    intro v hv
    simpa only [Bool.not_not] using (neighbors_spec.mp hv).1
  have yDeg : Y.card=G.degreeIn (sideList part c) y := by
    simpa only [Bool.not_not] using neighbors_card G part (!c) y
  have sides := Finset.card_le_card (Finset.union_subset aSide ySide)
  have counting := Finset.card_union_add_card_inter A Y
  have aFits := Finset.card_le_card aSide
  have yRoom := right y hy
  have two : 2≤(A∩Y).card := by omega
  have room := (lateShoreErase% Erdos556External.C13TerminalShoreRoutes.erase_cost) (A∩Y) x
  obtain ⟨last,hLast⟩ := Finset.card_pos.mp (by omega : 0<((A∩Y).erase x).card)
  obtain ⟨different,nodes⟩ := Finset.mem_erase.mp hLast
  obtain ⟨lastA,lastY⟩ := Finset.mem_inter.mp nodes
  have closing : G.Adj last y := G.symmetric (neighbors_spec.mp lastY).2
  let P := (A.erase x).erase last
  have free : 4≤P.card := by
    have once := (lateShoreErase% Erdos556External.C13TerminalShoreRoutes.erase_cost) A x
    have twice := (lateShoreErase% Erdos556External.C13TerminalShoreRoutes.erase_cost) (A.erase x) last
    change _≤P.card+1 at twice
    omega
  have includes (v : Fin n) (hv : v∈P) : v∈A ∧ v≠x ∧ v≠last := by
    obtain ⟨h,first⟩ := Finset.mem_erase.mp hv
    obtain ⟨diff,atA⟩ := Finset.mem_erase.mp first
    exact ⟨atA,diff,h⟩
  have degree (v : Fin n) (hv : v∈A) :
      (side part (!c)).card≤G.degreeIn (sideList part (!c)) v+f := by
    have due := (lateShoreRow% Erdos556External.C13BipartiteDefects.row_total) G part c v
    have small := loss v hv
    omega
  have xMargin := left x hx
  have lastMargin := degree last lastA
  let j := (l-3)/2
  have jFit : j≤4 := by dsimp [j];omega
  rw [show l=2*(j+1)+1 by dsimp [j];omega]
  exact C13FreshCommonNeighbours.from_shore_pool G part c j x last y (uSide hx) (aSide lastA) (vSide hy)
    different.symm closing P (jFit.trans free) (fun v hv=>aSide (includes v hv).1)
    (fun v hv=>(includes v hv).2) (by omega)
    (fun v hv=>by have := degree v (includes v hv).1;omega)
    (fun v hv=>by have := degree v (includes v hv).1;omega)
    (fun u hu v hv=>by have := degree u (includes u hu).1;have := degree v (includes v hv).1;omega)

structure Stock {n : Nat} (G : Graph n) (part : Fin n→Bool) (c : Bool) (d f g : Nat) where
  left : Finset (Fin n)
  right : Finset (Fin n)
  leftSide : left⊆side part c
  rightSide : right⊆side part (!c)
  leftOnly : Same G left
  rightOnly : Same G right
  across : Opposite G left right
  debt : let a := (side part c).card
    let b := (side part (!c)).card
    C13Order47OppositeCharge.debt (b-(f+3)) (a-rightThreshold d f g)
      (a-left.card) (b-right.card)≤d

theorem recruit {n : Nat} (G : Graph n) (part : Fin n→Bool) (c : Bool)
    (proper : ∀ x y,G.Adj x y→part x≠part y) (d f g : Nat)
    (upper : (side part c).card*(side part (!c)).card-G.edgeCount≤d)
    (ready : Ready (side part c).card (side part (!c)).card d f g) :
    Nonempty (Stock G part c d f g) := by
  classical
  let a := (side part c).card
  let b := (side part (!c)).card
  let A := (side part c).filter (fun v=>(defects G part c v).card≤f)
  let B := (side part (!c)).filter (fun v=>(defects G part (!c) v).card≤g)
  let s := rightThreshold d f g
  let U := retained G part c (f+3)
  let V := retained G part (!c) s
  have aBill := oriented G part proper c
  have bBill := oriented G part proper (!c)
  rw [Bool.not_not,Nat.mul_comm] at bBill
  change G.edgeCount+_ = a*b at aBill bBill
  change a*b-G.edgeCount≤d at upper
  have dA : (∑ x∈side part c,(defects G part c x).card)≤d := by omega
  have dB : (∑ x∈side part (!c),(defects G part (!c) x).card)≤d := by omega
  have countA : a-d/(f+1)≤A.card := helper_count G part c f d dA
  have countB : b-d/(g+1)≤B.card := by simpa only [Bool.not_not] using helper_count G part (!c) g d dB
  change Ready a b d f g at ready
  obtain ⟨aRoom,bRoom,aMargin,bMargin⟩ := ready
  have aFits : 6≤A.card := by omega
  have bFits : 6≤B.card := by omega
  have subA : A⊆side part c := Finset.filter_subset _ _
  have subB : B⊆side part (!c) := Finset.filter_subset _ _
  have subU : U⊆side part c := Finset.filter_subset _ _
  have subV : V⊆side part (!c) := Finset.filter_subset _ _
  have uDeg (v : Fin n) (hv : v∈U) : f+3≤G.degreeIn (sideList part (!c)) v :=
    (Finset.mem_filter.mp hv).2
  have vDeg (v : Fin n) (hv : v∈V) : s≤G.degreeIn (sideList part c) v := by
    simpa only [Bool.not_not] using (show s≤G.degreeIn (sideList part (!!c)) v from (Finset.mem_filter.mp hv).2)
  have aCap : A.card≤a := Finset.card_le_card subA
  have vHelp : a-A.card+2≤s := by
    have h := Nat.le_max_left (d/(f+1)+2) (g+2)
    change _≤s at h
    omega
  have vMin : g+2≤s := Nat.le_max_right _ _
  refine ⟨⟨U,V,subU,subV,?_,?_,?_,?_⟩⟩
  · exact same_from_helper G part c A U subA subU f (by omega) aFits
      (fun x hx=>(Finset.mem_filter.mp hx).2) (fun x hx=>(Nat.le_trans (by omega) (uDeg x hx)))
  · exact same_from_helper G part (!c) B V subB subV g (by rwa [Bool.not_not]) bFits
      (fun x hx=>(Finset.mem_filter.mp hx).2) (fun x hx=>by rw [Bool.not_not];exact vMin.trans (vDeg x hx))
  · exact across_helper G part c A U V subA subU subV f aMargin aFits
      (fun x hx=>(Finset.mem_filter.mp hx).2) uDeg (fun x hx=>vHelp.trans (vDeg x hx))
  have sFits : s≤a := max_le (by omega) (by omega)
  have fFits : f+3≤b := by omega
  have ledger := bills G part proper c (f+3) s fFits sFits
  have leftCard : U.card=a-(weak G part c (f+3)).card := retained_card G part c (f+3)
  have rightCard : V.card=b-(weak G part (!c) s).card := by
    simpa only [Bool.not_not] using retained_card G part (!c) s
  have pFit := Finset.card_le_card (Finset.filter_subset _ _ :
    weak G part c (f+3)⊆side part c)
  have qFit := Finset.card_le_card (Finset.filter_subset _ _ :
    weak G part (!c) s⊆side part (!c))
  change (weak G part c (f+3)).card≤a at pFit
  change (weak G part (!c) s).card≤b at qFit
  change C13Order47OppositeCharge.debt (b-(f+3)) (a-s) (a-U.card) (b-V.card)≤d
  rw [leftCard,rightCard,show a-(a-(weak G part c (f+3)).card)=(weak G part c (f+3)).card by omega,
    show b-(b-(weak G part (!c) s).card)=(weak G part (!c) s).card by omega]
  exact ledger.trans upper

#print axioms recruit
end Erdos556External.C13Order49JointShoreRoutes
