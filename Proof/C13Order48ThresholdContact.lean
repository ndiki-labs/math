module
import all C13Order48ThresholdRoutes
import all C13Order47TwoShoreBudget

/-! Christian Hissibini, private. Apply the chosen thresholds to the
physical two-pentagon cut at order 48. -/
namespace Erdos556External.C13Order48ThresholdContact

open RamseyC12 C12RostaFrame C12RostaRed C13ShortestOddRim
open C12ShortCircumference (relation edge_count)
open C13BipartiteDefects (side sideList oriented defects)
open C13TerminalMarking (retained weak retained_card)
open C13Order46ShoreRoutes (marked_loss opposite_disjoint)
open C13Order47TwoShoreBudget (rowCap)
open C13Order47AttachmentSums
open C13RimCutContacts (count)
open C13Order48ThresholdRoutes (cost cutoff)
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384

def capTwo (a b h l u v p q r s k : Nat) : Nat :=
  let first := rowCap a p r k+rowCap b q s k
  if 6≤a-p ∧ 6≤b-q ∧
      ((a-v+2≤a-p ∧ 2*h+6≤b) ∨ (b-u+2≤b-q ∧ 2*l+6≤a)) then
    min first (4*(r+s)+(if 2≤k then max (max (a-r) (b-s)) 4 else 2*max (max (a-r) (b-s)) 2))
  else first

private theorem shoreCharge {n m : Nat} (G : Graph n) (P Q : Rim G 5) (F : Fin m ↪ Fin n)
    (apart : Disjoint (Set.range P.vertices) (Set.range Q.vertices))
    (pc : Disjoint (Set.range P.vertices) (Set.range F)) (qc : Disjoint (Set.range Q.vertices) (Set.range F))
    (short : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13)
    (part : Fin m→Bool) (c : Bool) (h u k : Nat)
    (common : 2*h+5≤(side part (!c)).card) (minimum : h+2≤u)
    (majority : 0<k → (side part (!c)).card<2*u) (positive : 0<k → 0<count P Q) :
    let H := relation (G.induced F F.injective)
    let a := (side part c).card
    let b := (side part (!c)).card
    let p := (weak H part c (b-h)).card
    let r := (weak H part c u).card
    let U := retained H part c u
    let A := retained H part c (b-h)
    (∑ x∈side part c,(charge P F x+charge Q F x))≤rowCap a p r k ∧
    (6≤A.card →
      (∑ x∈U,charge P F x)≤max U.card 2 ∧ (∑ x∈U,charge Q F x)≤max U.card 2 ∧
      (0<k → (∑ x∈U,charge P F x)+(∑ x∈U,charge Q F x)≤max U.card 4) ∧
      (∀ {x y},x∈U→y∈U→x≠y→0<k→∀ l,2≤l→l≤10→l%2=0→Nonempty (H.SimplePath l x y))) := by
  classical
  let H := relation (G.induced F F.injective)
  let S := side part c
  let a := S.card
  let b := (side part (!c)).card
  let p := (weak H part c (b-h)).card
  let r := (weak H part c u).card
  let U := retained H part c u
  let A := retained H part c (b-h)
  let f := charge P F
  let g := charge Q F
  have uSub : U⊆S := Finset.filter_subset _ _
  have aSub : A⊆S := Finset.filter_subset _ _
  have aSize : A.card=a-p := retained_card H part c (b-h)
  have uSize : U.card=a-r := retained_card H part c u
  have rFit : r≤a := Finset.card_le_card (Finset.filter_subset _ _)
  have xLoss (x : Fin m) (hx : x∈A) : (defects H part c x).card≤h := marked_loss H part c hx
  have floor (x : Fin m) (hx : x∈U) : u≤H.degreeIn (sideList part (!c)) x := (Finset.mem_filter.mp hx).2
  have fCap (x : Fin m) : f x≤2 := cap G P F short pc x
  have gCap (x : Fin m) : g x≤2 := cap G Q F short qc x
  have total (x : Fin m) (_ : x∈S) : f x+g x≤4 := Nat.add_le_add (fCap x) (gCap x)
  have rest := complement S U uSub (fun x=>f x+g x) total
  have free := complement S (∅ : Finset (Fin m)) (Finset.empty_subset _) (fun x=>f x+g x) total
  simp only [Finset.sum_empty,Finset.card_empty,Nat.sub_zero,Nat.zero_add] at free
  change _≤_+4*(a-U.card) at rest
  rw [show a-U.card=r by omega] at rest
  have split : (∑ x∈U,(f x+g x))=(∑ x∈U,f x)+(∑ x∈U,g x) := Finset.sum_add_distrib
  have both {x y : Fin m} (hx : x∈U) (hy : y∈U) (ne : x≠y) (j : Nat)
      (lo : 1≤j) (hi : j≤4) (space : j+2≤A.card) : Nonempty (H.SimplePath (2*(j+1)) x y) :=
    C13Order47AuxiliaryRoutes.even H part c A aSub h common xLoss (uSub hx) (uSub hy) ne
      (minimum.trans (floor x hx)) (minimum.trans (floor y hy)) j lo hi space
  have upper (six : 6≤A.card) :
      (∑ x∈U,f x)≤max U.card 2 ∧ (∑ x∈U,g x)≤max U.card 2 ∧
      (0<k→(∑ x∈U,f x)+(∑ x∈U,g x)≤max U.card 4) ∧
      (∀ {x y},x∈U→y∈U→x≠y→0<k→∀ l,2≤l→l≤10→l%2=0→Nonempty (H.SimplePath l x y)) := by
    have paths {x y : Fin m} (hx : x∈U) (hy : y∈U) (ne : x≠y) :
        C13TerminalPentagonAnchors.ReturnOptions H x y :=
      Or.inl ⟨both hx hy ne 3 (by decide) (by decide) (by omega),both hx hy ne 4 (by decide) (by decide) six⟩
    have capP := lone G P F short avoid pc U @paths
    have capQ := lone G Q F short avoid qc U @paths
    have all {x y : Fin m} (hx : x∈U) (hy : y∈U) (ne : x≠y) (pos : 0<k) :
         ∀ l,2≤l→l≤10→l%2=0→Nonempty (H.SimplePath l x y) :=
      C13Order47AuxiliaryRoutes.even_full H part c A aSub h u common xLoss six minimum (majority pos)
        (uSub hx) (uSub hy) ne (floor x hx) (floor y hy)
    refine ⟨capP,capQ,?_,@all⟩
    intro pos
    exact joined U f g (fun x _=>fCap x) (fun x _=>gCap x) capP capQ
      (fun x hx y hy ne=>one_bridge G P Q F apart pc qc avoid (positive pos) (all hx hy ne pos))
  refine ⟨?_,upper⟩
  change (∑ x∈S,(f x+g x))≤rowCap a p r k
  unfold rowCap
  rw [←aSize,←uSize]
  by_cases six : 6≤A.card
  · rw [ite_eq_left six]
    obtain ⟨pU,qU,merge,_⟩ := upper six
    rw [split] at rest
    by_cases zero : k=0
    · rw [ite_eq_left zero]
      omega
    rw [ite_eq_right zero]
    have h := merge (Nat.pos_of_ne_zero zero)
    omega
  rw [ite_eq_right six]
  by_cases five : 5≤A.card
  · rw [ite_eq_left five]
    have paths {x y : Fin m} (hx : x∈U) (hy : y∈U) (ne : x≠y) : Nonempty (H.SimplePath 8 x y) :=
      both hx hy ne 3 (by decide) (by decide) five
    have h : (∑ x∈U,f x)≤U.card+1 := eight G P F short avoid pc U @paths
    have h' : (∑ x∈U,g x)≤U.card+1 := eight G Q F short avoid qc U @paths
    rw [split] at rest
    exact le_min free (by omega)
  rw [ite_eq_right five]
  exact free

private theorem paid_max (d L R D E e total overlap left right : Nat)
    (dEq : e+d=total) (leftEq : e+left=total) (rightEq : e+right=total)
    (lFit : L≤left) (rFit : R≤right) (lFull : L≤D) (rFull : R≤E)
    (paid : e+D+E≤total+overlap) :
    max (max L R) (L+R-overlap)≤d := by
  exact max_le (max_le (by omega) (by omega)) (by omega)

private theorem combine_strong (L R U V x y r s : Nat)
    (left : L≤U+4*r) (right : R≤V+4*s)
    (capU : U≤max x 4) (capV : V≤max y 4) (zero : U=0 ∨ V=0) :
    L+R≤4*(r+s)+max (max x y) 4 := by
  have maxX : max x 4≤max (max x y) 4 := max_le_max (Nat.le_max_left _ _) (le_refl _)
  have maxY : max y 4≤max (max x y) 4 := max_le_max (Nat.le_max_right _ _) (le_refl _)
  rcases zero with h|h <;> omega

private theorem combine_narrow (L R P Q P' Q' x y r s : Nat)
    (left : L≤P+Q+4*r) (right : R≤P'+Q'+4*s)
    (capP : P≤max x 2) (capQ : Q≤max x 2)
    (capP' : P'≤max y 2) (capQ' : Q'≤max y 2)
    (zeroP : P=0 ∨ P'=0) (zeroQ : Q=0 ∨ Q'=0) :
    L+R≤4*(r+s)+2*max (max x y) 2 := by
  have maxX : max x 2≤max (max x y) 2 := max_le_max (Nat.le_max_left _ _) (le_refl _)
  have maxY : max y 2≤max (max x y) 2 := max_le_max (Nat.le_max_right _ _) (le_refl _)
  rcases zeroP with h|h <;> rcases zeroQ with h'|h' <;> omega

set_option maxHeartbeats 0 in
theorem account {n m : Nat} (G : Graph n) (P Q : Rim G 5) (F : Fin m ↪ Fin n)
    (apart : Disjoint (Set.range P.vertices) (Set.range Q.vertices))
    (pc : Disjoint (Set.range P.vertices) (Set.range F)) (qc : Disjoint (Set.range Q.vertices) (Set.range F))
    (short : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13)
    (part : Fin m→Bool) (c : Bool) (proper : ∀ x y,(relation (G.induced F F.injective)).Adj x y→part x≠part y)
    (h l u v k : Nat)
    (hh : 2*h+5≤(side part (!c)).card) (ll : 2*l+5≤(side part c).card)
    (uu : h+2≤u ∧ u≤(side part (!c)).card-h) (vv : l+2≤v ∧ v≤(side part c).card-l)
    (leftMajority : 0<k→(side part (!c)).card<2*u)
    (rightMajority : 0<k→(side part c).card<2*v)
    (bridge : 0<k→0<count P Q) (strong : 2≤k→2≤count P Q) :
    ∃ p q r s : Nat,
      let a := (side part c).card
      let b := (side part (!c)).card
      let d := a*b-(G.induced F F.injective).edgeCount
      r≤p ∧ s≤q ∧ p≤a ∧ q≤b ∧
      max (max (cost b h u p r) (cost a l v q s))
        (cost b h u p r+cost a l v q s-p*q)≤d ∧
      (∑ x,(charge P F x+charge Q F x))≤capTwo a b h l u v p q r s k := by
  classical
  let H := relation (G.induced F F.injective)
  let X := side part c
  let Y := side part (!c)
  let a := X.card
  let b := Y.card
  let d := a*b-(G.induced F F.injective).edgeCount
  let D := weak H part c (b-h)
  let E := weak H part (!c) (a-l)
  let p := D.card
  let q := E.card
  let R := weak H part c u
  let S := weak H part (!c) v
  let r := R.card
  let s := S.card
  let U := retained H part c u
  let V := retained H part (!c) v
  let A := retained H part c (b-h)
  let B := retained H part (!c) (a-l)
  obtain ⟨rSub,first⟩ := cutoff H part c h u uu.1 uu.2
  obtain ⟨sSub,second⟩ := cutoff H part (!c) l v vv.1 (by simpa only [Bool.not_not] using vv.2)
  change R⊆D at rSub
  change cost b h u p r≤_ at first
  rw [Bool.not_not] at sSub second
  change S⊆E at sSub
  change cost a l v q s≤_ at second
  have dSub : D⊆X := Finset.filter_subset _ _
  have eSub : E⊆Y := Finset.filter_subset _ _
  have uSub : U⊆X := Finset.filter_subset _ _
  have vSub : V⊆Y := Finset.filter_subset _ _
  have uSize : U.card=a-r := retained_card H part c u
  have vSize : V.card=b-s := retained_card H part (!c) v
  have aSize : A.card=a-p := retained_card H part c (b-h)
  have bSize : B.card=b-q := retained_card H part (!c) (a-l)
  have edgeH : H.edgeCount=(G.induced F F.injective).edgeCount := edge_count _
  have joint := C13DefectPacking.pays H part proper c D E ∅ ∅ dSub eSub
    (Finset.empty_subset _) (Finset.empty_subset _) (by simp) (by simp) (by simp)
  simp only [Finset.card_empty,Nat.zero_mul,Nat.add_zero,edgeH] at joint
  have left := oriented H part proper c
  have right := oriented H part proper (!c)
  rw [edgeH] at left
  rw [edgeH,Bool.not_not] at right
  change _+(∑ x∈X,(defects H part c x).card)=a*b at left
  change _+(∑ y∈Y,(defects H part (!c) y).card)=b*a at right
  rw [Nat.mul_comm b a] at right
  have lo := (first.trans (Finset.sum_le_sum_of_subset dSub))
  have ro := (second.trans (Finset.sum_le_sum_of_subset eSub))
  change cost b h u p r≤(∑ x∈D,(defects H part c x).card) at first
  change cost a l v q s≤(∑ y∈E,(defects H part (!c) y).card) at second
  change _+(∑ x∈D,(defects H part c x).card)+(∑ y∈E,(defects H part (!c) y).card)≤a*b+p*q at joint
  have budget : max (max (cost b h u p r) (cost a l v q s)) (cost b h u p r+cost a l v q s-p*q)≤d := by
    have defD : (G.induced F F.injective).edgeCount+d=a*b := by
      exact Nat.add_sub_of_le (Nat.le.intro left)
    exact paid_max _ _ _ _ _ _ _ _ _ _ defD left right lo ro first second joint
  let f := charge P F
  let g := charge Q F
  have cp (x : Fin m) : f x≤2 := cap G P F short pc x
  have cq (x : Fin m) : g x≤2 := cap G Q F short qc x
  have both (x : Fin m) : f x+g x≤4 := Nat.add_le_add (cp x) (cq x)
  have xRest := complement X U uSub (fun x=>f x+g x) (fun x _=>both x)
  have yRest := complement Y V vSub (fun x=>f x+g x) (fun x _=>both x)
  have cover : X∪Y=Finset.univ := by
    ext x
    change x∈side part c∪side part (!c) ↔ _
    rw [Finset.mem_union,C13BipartiteDefects.member,C13BipartiteDefects.member]
    cases part x <;> cases c <;> simp
  have whole := Finset.sum_union (f:=fun x=>f x+g x)
    (opposite_disjoint part c (Finset.Subset.refl X) (Finset.Subset.refl Y))
  change (∑ x∈X∪Y,(f x+g x))=(∑ x∈X,(f x+g x))+(∑ x∈Y,(f x+g x)) at whole
  rw [cover] at whole
  obtain ⟨xCap,xStrong⟩ := shoreCharge G P Q F apart pc qc short avoid part c h u k hh uu.1 leftMajority bridge
  obtain ⟨yCap,yStrong⟩ := shoreCharge G P Q F apart pc qc short avoid part (!c) l v k
    (by simpa only [Bool.not_not] using ll) vv.1
    (fun hk=>by simpa only [Bool.not_not] using rightMajority hk) bridge
  rw [Bool.not_not] at yCap yStrong
  change (∑ x∈X,(f x+g x))≤rowCap a p r k at xCap
  change (∑ x∈Y,(f x+g x))≤rowCap b q s k at yCap
  refine ⟨p,q,r,s,Finset.card_le_card rSub,Finset.card_le_card sSub,Finset.card_le_card dSub,
    Finset.card_le_card eSub,budget,?_⟩
  change (∑ x,(f x+g x))≤capTwo a b h l u v p q r s k
  rw [whole]
  unfold capTwo
  by_cases enabled : 6≤a-p ∧ 6≤b-q ∧
      ((a-v+2≤a-p ∧ 2*h+6≤b) ∨ (b-u+2≤b-q ∧ 2*l+6≤a))
  · rw [ite_eq_left enabled]
    have uRooms : 6≤A.card := aSize.symm ▸ enabled.1
    have vRooms : 6≤B.card := bSize.symm ▸ enabled.2.1
    obtain ⟨pU,qU,togetherU,evenU⟩ := xStrong uRooms
    obtain ⟨pV,qV,togetherV,evenV⟩ := yStrong vRooms
    have odd {x y : Fin m} (hx : x∈U) (hy : y∈V) :
        ∀ w,3≤w→w≤11→w%2=1→Nonempty (H.SimplePath w x y) := by
      have uDeg : u≤H.degreeIn (sideList part (!c)) x := (Finset.mem_filter.mp hx).2
      have vDeg : v≤H.degreeIn (sideList part c) y := by simpa only [Bool.not_not] using (Finset.mem_filter.mp hy).2
      have uLoss (x : Fin m) (hx : x∈A) : (defects H part c x).card≤h := marked_loss H part c hx
      have vLoss (x : Fin m) (hx : x∈B) : (defects H part (!c) x).card≤l :=
        marked_loss H part (!c) (by simpa only [Bool.not_not] using hx)
      rcases enabled.2.2 with ⟨endRoom,common⟩|⟨endRoom,common⟩
      · exact C13Order48ThresholdRoutes.across_from H part c A (Finset.filter_subset _ _) h v uLoss
          common uRooms (by rw [aSize]; exact endRoom) (uSub hx) (vSub hy) (uu.1.trans uDeg) vDeg
      intro length lo hi par
      obtain ⟨walk⟩ := C13Order48ThresholdRoutes.across_from H part (!c) B (Finset.filter_subset _ _) l u vLoss
        (by simpa only [Bool.not_not] using common) vRooms (by rw [bSize]; exact endRoom)
        (vSub hy) (by simpa only [Bool.not_not] using uSub hx) (by simpa only [Bool.not_not] using vv.1.trans vDeg) uDeg length lo hi par
      exact ⟨walk.reverse⟩
    have rSize : r≤a := (Finset.card_le_card rSub).trans (Finset.card_le_card dSub)
    have sSize : s≤b := (Finset.card_le_card sSub).trans (Finset.card_le_card eSub)
    have leftR : a-U.card=r := by rw [uSize]; exact Nat.sub_sub_self rSize
    have rightR : b-V.card=s := by rw [vSize]; exact Nat.sub_sub_self sSize
    change _≤_+4*(a-U.card) at xRest
    change _≤_+4*(b-V.card) at yRest
    rw [leftR] at xRest
    rw [rightR] at yRest
    have sU : (∑ x∈U,(f x+g x))=(∑ x∈U,f x)+(∑ x∈U,g x) := Finset.sum_add_distrib
    have sV : (∑ x∈V,(f x+g x))=(∑ x∈V,f x)+(∑ x∈V,g x) := Finset.sum_add_distrib
    apply le_min (Nat.add_le_add xCap yCap)
    by_cases two : 2≤k
    · rw [ite_eq_left two]
      have allCut : 2≤count P Q := strong two
      have reverse : 2≤count Q P := by rwa [C13RimCutContacts.symmetric]
      have forbid (x : Fin m) (hx : x∈U) (y : Fin m) (hy : y∈V) (px : 0<f x+g x) (qy : 0<f y+g y) : False := by
        have first : 0<f x ∨ 0<g x := Nat.add_pos_iff_pos_or_pos.mp px
        have second : 0<f y ∨ 0<g y := Nat.add_pos_iff_pos_or_pos.mp qy
        rcases first with fx|gx <;> rcases second with fy|gy
        · exact opposite_rim G P F pc avoid (fun w lo hi par=>odd hx hy w (by omega) hi par) fx fy
        · exact two_bridges G P Q F apart pc qc avoid allCut
            (fun w lo hi par=>odd hx hy w (by omega) (by omega) par) fx gy
        · exact two_bridges G Q P F apart.symm qc pc avoid reverse
            (fun w lo hi par=>odd hx hy w (by omega) (by omega) par) gx fy
        exact opposite_rim G Q F qc avoid (fun w lo hi par=>odd hx hy w (by omega) hi par) gx gy
      have first : (∑ x∈U,(f x+g x))≤max U.card 4 := by
        rw [sU];exact togetherU (by omega : 0<k)
      have second : (∑ x∈V,(f x+g x))≤max V.card 4 := by
        rw [sV];exact togetherV (by omega : 0<k)
      rw [uSize] at first
      rw [vSize] at second
      exact combine_strong _ _ _ _ _ _ _ _ xRest yRest first second
        (no_coexistence U V (fun x=>f x+g x) (fun x=>f x+g x) forbid)
    rw [ite_eq_right two]
    have zeroP := no_coexistence U V f f (fun x hx y hy=>opposite_rim G P F pc avoid
      (fun w lo hi par=>odd hx hy w (by omega) hi par))
    have zeroQ := no_coexistence U V g g (fun x hx y hy=>opposite_rim G Q F qc avoid
      (fun w lo hi par=>odd hx hy w (by omega) hi par))
    rw [sU] at xRest
    rw [sV] at yRest
    change (∑ x∈U,f x)≤max U.card 2 at pU
    change (∑ x∈U,g x)≤max U.card 2 at qU
    change (∑ x∈V,f x)≤max V.card 2 at pV
    change (∑ x∈V,g x)≤max V.card 2 at qV
    rw [uSize] at pU qU
    rw [vSize] at pV qV
    exact combine_narrow _ _ _ _ _ _ _ _ _ _ xRest yRest pU qU pV qV zeroP zeroQ
  rw [ite_eq_right enabled]
  exact Nat.add_le_add xCap yCap

#print axioms account
end Erdos556External.C13Order48ThresholdContact

