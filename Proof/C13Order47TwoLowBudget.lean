module
import all C13Order47TwoShoreBudget

/-! Christian Hissibini, private. The low-defect two-pentagon remainder
has all the required returns between retained endpoints. -/
namespace Erdos556External.C13Order47TwoLowBudget

open RamseyC12 C12RostaFrame C12RostaRed C13ShortestOddRim
open C12ShortCircumference (relation edge_count)
open C13BipartiteDefects (side sideList size_sum oriented defects)
open C13TerminalMarking (retained weak retained_card bills)
open C13Order46ShoreRoutes (marked_loss opposite_disjoint)
open C13RimCutContacts (count)
open C13Order47AttachmentSums
open C13Order47OppositeCharge (debt)
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384

def lowCap (a b p q k : Nat) : Nat :=
  let u := a-p
  let v := b-q
  let base := 2*max (max u v) 2
  4*(p+q)+(if k=0 then base else if k=1 then min base (max u 4+max v 4) else max (max u v) 4)

theorem low {n m : Nat} (G : Graph n) (P Q : Rim G 5) (L : Fin m ↪ Fin n)
    (apart : Disjoint (Set.range P.vertices) (Set.range Q.vertices))
    (pc : Disjoint (Set.range P.vertices) (Set.range L)) (qc : Disjoint (Set.range Q.vertices) (Set.range L))
    (short : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13)
    (part : Fin m→Bool) (c : Bool) (proper : ∀ x y,(relation (G.induced L L.injective)).Adj x y→part x≠part y)
    (largeA : 17≤(side part c).card) (largeB : 19≤(side part (!c)).card)
    (small : (side part c).card*(side part (!c)).card-(G.induced L L.injective).edgeCount≤23)
    (k : Nat) (cut : k=0 ↔ count P Q=0) (strong : 2≤k → 2≤count P Q) :
    ∃ p q : Nat,
      let a := (side part c).card
      let b := (side part (!c)).card
      p≤a ∧ q≤b ∧ debt 5 5 p q≤a*b-(G.induced L L.injective).edgeCount ∧
      (∑ x, (charge P L x+charge Q L x))≤lowCap a b p q k := by
  classical
  let H := relation (G.induced L L.injective)
  let X := side part c
  let Y := side part (!c)
  let a := X.card
  let b := Y.card
  let U := retained H part c (b-5)
  let V := retained H part (!c) (a-5)
  let p := (weak H part c (b-5)).card
  let q := (weak H part (!c) (a-5)).card
  let f := charge P L
  let g := charge Q L
  change 17≤a at largeA
  change 19≤b at largeB
  have uSub : U⊆X := Finset.filter_subset _ _
  have vSub : V⊆Y := Finset.filter_subset _ _
  have pFit : p≤a := Finset.card_le_card (Finset.filter_subset _ _)
  have qFit : q≤b := Finset.card_le_card (Finset.filter_subset _ _)
  have uSize : U.card=a-p := retained_card H part c (b-5)
  have vSize : V.card=b-q := by simpa only [Bool.not_not] using retained_card H part (!c) (a-5)
  have Udegree (x : Fin m) (hx : x∈U) : b-5≤H.degreeIn (sideList part (!c)) x := (Finset.mem_filter.mp hx).2
  have Vdegree (x : Fin m) (hx : x∈V) : a-5≤H.degreeIn (sideList part c) x := by
    have h := (Finset.mem_filter.mp hx).2
    simpa only [Bool.not_not] using h
  have uLoss (x : Fin m) (hx : x∈U) : (defects H part c x).card≤5 := marked_loss H part c hx
  have vLoss (x : Fin m) (hx : x∈V) : (defects H part (!c) x).card≤5 :=
    marked_loss H part (!c) (by simpa only [Bool.not_not] using hx)
  have paid := bills H part proper c (b-5) (a-5) (Nat.sub_le _ _) (Nat.sub_le _ _)
  change max (max (p*(b-(b-5)+1)) (q*(a-(a-5)+1)))
    (p*(b-(b-5)+1)+q*(a-(a-5)+1)-p*q)≤a*b-H.edgeCount at paid
  rw [show b-(b-5)+1=6 by omega,show a-(a-5)+1=6 by omega] at paid
  rw [show H.edgeCount=(G.induced L L.injective).edgeCount from edge_count _] at paid
  change debt 5 5 p q≤a*b-(G.induced L L.injective).edgeCount at paid
  have individual := max_le_iff.mp (max_le_iff.mp (paid.trans small)).1
  change p*6≤23 ∧ q*6≤23 at individual
  have uRoom : 7≤U.card := by omega
  have vRoom : 6≤V.card := by omega
  have evenU {x y : Fin m} (hx : x∈U) (hy : y∈U) (ne : x≠y) :
      ∀ l,2≤l→l≤10→l%2=0→Nonempty (H.SimplePath l x y) :=
    C13Order47AuxiliaryRoutes.even_full H part c U uSub 5 (b-5) (by change 15≤b;omega)
      uLoss (by omega) (by omega) (by change b<2*(b-5);omega)
      (uSub hx) (uSub hy) ne (Udegree x hx) (Udegree y hy)
  have evenV {x y : Fin m} (hx : x∈V) (hy : y∈V) (ne : x≠y) :
      ∀ l,2≤l→l≤10→l%2=0→Nonempty (H.SimplePath l x y) :=
    C13Order47AuxiliaryRoutes.even_full H part (!c) V vSub 5 (a-5)
      (by rw [Bool.not_not];change 15≤a;omega) vLoss vRoom (by omega)
      (by rw [Bool.not_not];change a<2*(a-5);omega) (vSub hx) (vSub hy) ne
      (by simpa only [Bool.not_not] using Vdegree x hx)
      (by simpa only [Bool.not_not] using Vdegree y hy)
  have odd {x y : Fin m} (hx : x∈U) (hy : y∈V) :
      ∀ l,3≤l→l≤11→l%2=1→Nonempty (H.SimplePath l x y) :=
    C13OppositeThresholdRoutes.paths H part c U uSub 5 5 (by omega) uRoom
      (by change 16≤b;omega) uLoss hx (vSub hy) (vLoss y hy)
  have onU {x y : Fin m} (hx : x∈U) (hy : y∈U) (ne : x≠y) :
      C13TerminalPentagonAnchors.ReturnOptions H x y :=
    Or.inl ⟨evenU hx hy ne 8 (by decide) (by decide) (by decide),
      evenU hx hy ne 10 (by decide) (by decide) (by decide)⟩
  have onV {x y : Fin m} (hx : x∈V) (hy : y∈V) (ne : x≠y) :
      C13TerminalPentagonAnchors.ReturnOptions H x y :=
    Or.inl ⟨evenV hx hy ne 8 (by decide) (by decide) (by decide),
      evenV hx hy ne 10 (by decide) (by decide) (by decide)⟩
  have fU : (∑ x∈U,f x)≤max U.card 2 := lone G P L short avoid pc U @onU
  have gU : (∑ x∈U,g x)≤max U.card 2 := lone G Q L short avoid qc U @onU
  have fV : (∑ x∈V,f x)≤max V.card 2 := lone G P L short avoid pc V @onV
  have gV : (∑ x∈V,g x)≤max V.card 2 := lone G Q L short avoid qc V @onV
  have fBoth : (∑ x∈U,f x)+(∑ x∈V,f x)≤max (max U.card V.card) 2 := by
    have zero := no_coexistence U V f f (fun x hx y hy=>
      opposite_rim G P L pc avoid (fun l lo hi par=>odd hx hy l (by omega) hi par))
    rcases zero with z|z
    · rw [z,Nat.zero_add];exact fV.trans (max_le_max (Nat.le_max_right _ _) (Nat.le_refl _))
    rw [z,Nat.add_zero];exact fU.trans (max_le_max (Nat.le_max_left _ _) (Nat.le_refl _))
  have gBoth : (∑ x∈U,g x)+(∑ x∈V,g x)≤max (max U.card V.card) 2 := by
    have zero := no_coexistence U V g g (fun x hx y hy=>
      opposite_rim G Q L qc avoid (fun l lo hi par=>odd hx hy l (by omega) hi par))
    rcases zero with z|z
    · rw [z,Nat.zero_add];exact gV.trans (max_le_max (Nat.le_max_right _ _) (Nat.le_refl _))
    rw [z,Nat.add_zero];exact gU.trans (max_le_max (Nat.le_max_left _ _) (Nat.le_refl _))
  have all (x : Fin m) : f x+g x≤4 := by
    have h : f x≤2 := cap G P L short pc x
    have h' : g x≤2 := cap G Q L short qc x
    omega
  have left := complement X U uSub (fun x=>f x+g x) (fun x _=>all x)
  have right := complement Y V vSub (fun x=>f x+g x) (fun x _=>all x)
  change _≤_+4*(a-U.card) at left
  change _≤_+4*(b-V.card) at right
  rw [show a-U.card=p by omega] at left
  rw [show b-V.card=q by omega] at right
  have cover : X∪Y=Finset.univ := by
    ext x
    change x∈side part c∪side part (!c) ↔ x∈(Finset.univ : Finset (Fin m))
    rw [Finset.mem_union,C13BipartiteDefects.member,C13BipartiteDefects.member]
    cases hv : part x <;> cases c <;> simp
  have apartShore := opposite_disjoint part c (Finset.Subset.refl X) (Finset.Subset.refl Y)
  have whole := Finset.sum_union (f:=fun x=>f x+g x) apartShore
  change (∑ x∈X∪Y,(f x+g x))=(∑ x∈X,(f x+g x))+(∑ x∈Y,(f x+g x)) at whole
  rw [cover] at whole
  refine ⟨p,q,pFit,qFit,paid,?_⟩
  change (∑ x,(f x+g x))≤lowCap a b p q k
  rw [whole]
  unfold lowCap
  rw [←uSize,←vSize]
  change _≤4*(p+q)+(if k=0 then 2*max (max U.card V.card) 2 else if k=1 then
    min (2*max (max U.card V.card) 2) (max U.card 4+max V.card 4) else max (max U.card V.card) 4)
  have splitU : (∑ x∈U,(f x+g x))=(∑ x∈U,f x)+(∑ x∈U,g x) := Finset.sum_add_distrib
  have splitV : (∑ x∈V,(f x+g x))=(∑ x∈V,f x)+(∑ x∈V,g x) := Finset.sum_add_distrib
  by_cases k0 : k=0
  · rw [ite_eq_left k0]
    rw [splitU] at left
    rw [splitV] at right
    omega
  rw [ite_eq_right k0]
  have kpos : 0<count P Q := Nat.pos_of_ne_zero (fun h=>k0 (cut.mpr h))
  have onLeft := joined U f g (fun x _=>cap G P L short pc x) (fun x _=>cap G Q L short qc x) fU gU
    (fun x hx y hy ne=>one_bridge G P Q L apart pc qc avoid kpos (evenU hx hy ne))
  have onRight := joined V f g (fun x _=>cap G P L short pc x) (fun x _=>cap G Q L short qc x) fV gV
    (fun x hx y hy ne=>one_bridge G P Q L apart pc qc avoid kpos (evenV hx hy ne))
  by_cases k1 : k=1
  · rw [ite_eq_left k1]
    by_cases small : 2*max (max U.card V.card) 2≤max U.card 4+max V.card 4
    · rw [min_eq_left small]
      rw [splitU] at left
      rw [splitV] at right
      omega
    rw [min_eq_right (by omega)]
    rw [←splitU] at onLeft
    rw [←splitV] at onRight
    omega
  rw [ite_eq_right k1]
  have enough : 2≤count P Q := strong (by omega)
  have reverseCount : 2≤count Q P := by rwa [C13RimCutContacts.symmetric]
  have cross (x : Fin m) (hx : x∈U) (y : Fin m) (hy : y∈V)
      (xActive : 0<f x+g x) (yActive : 0<f y+g y) : False := by
    have xa : 0<f x ∨ 0<g x := by omega
    have ya : 0<f y ∨ 0<g y := by omega
    rcases xa with xa|xa <;> rcases ya with ya|ya
    · exact opposite_rim G P L pc avoid (fun l lo hi par=>odd hx hy l (by omega) hi par) xa ya
    · exact two_bridges G P Q L apart pc qc avoid enough (fun l lo hi par=>odd hx hy l (by omega) (by omega) par) xa ya
    · exact two_bridges G Q P L apart.symm qc pc avoid reverseCount
        (fun l lo hi par=>odd hx hy l (by omega) (by omega) par) xa ya
    · exact opposite_rim G Q L qc avoid (fun l lo hi par=>odd hx hy l (by omega) hi par) xa ya
  have UCap : (∑ x∈U,(f x+g x))≤max (max U.card V.card) 4 := by
    rw [splitU];exact onLeft.trans (max_le_max (Nat.le_max_left _ _) (Nat.le_refl _))
  have VCap : (∑ x∈V,(f x+g x))≤max (max U.card V.card) 4 := by
    rw [splitV];exact onRight.trans (max_le_max (Nat.le_max_right _ _) (Nat.le_refl _))
  rcases no_coexistence U V (fun x=>f x+g x) (fun x=>f x+g x) cross with z|z <;> omega

#print axioms low
end Erdos556External.C13Order47TwoLowBudget

