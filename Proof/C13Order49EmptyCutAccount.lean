module
public meta import Lean.PrivateName
import all C13Order48ThresholdContact
import all C13Order49WeakPentagonContacts
import all C13Order47TwoShoreBudget

/-! Christian Hissibini, private. Apply the chosen thresholds to the
physical empty cut at order 49 and use the stable-set cap. -/
namespace Erdos556External.C13Order49EmptyCutAccount

open RamseyC12 C12RostaFrame C12RostaRed C13ShortestOddRim
open C12ShortCircumference (relation edge_count)
open C13BipartiteDefects (side sideList oriented defects independent)
open C13TerminalMarking (retained weak retained_card)
open C13Order46ShoreRoutes (marked_loss opposite_disjoint)
open C13Order47TwoShoreBudget (rowCap)
open C13Order47AttachmentSums
open C13RimCutContacts (count)
open C13Order48ThresholdRoutes (cost cutoff)
open C13TerminalChain (Chain)
open C13Order49JointShoreRoutes (Same)
open C13BipartiteBlock (StableCap)
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 16384

macro "thresholdContact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13Order48ThresholdContact name.getId))

def Within (a b h l u v p q : Nat) : Prop :=
  6≤a-p ∧ 6≤b-q ∧
    ((a-v+2≤a-p ∧ 2*h+6≤b) ∨ (b-u+2≤b-q ∧ 2*l+6≤a))

instance (a b h l u v p q : Nat) : Decidable (Within a b h l u v p q) := by
  unfold Within
  infer_instance

def Possible (a b h l u v p q r s : Nat) : Prop :=
  (6≤a-p→a-r≤17) ∧ (6≤b-q→b-s≤17) ∧
    (Within a b h l u v p q → ¬(a-r=17 ∧ b-s=17))

instance (a b h l u v p q r s : Nat) : Decidable (Possible a b h l u v p q r s) := by
  unfold Possible
  infer_instance

def shoreBound (a p r : Nat) : Nat :=
  if 6≤a-p ∧ a-r=17 then 4*r+4 else rowCap a p r 0

def cash (a b h l u v p q r s : Nat) : Nat :=
  let split := shoreBound a p r+shoreBound b q s
  if Within a b h l u v p q then
    min split (4*(r+s)+(if max (a-r) (b-s)=17 then 4 else 2*max (max (a-r) (b-s)) 2))
  else split

private theorem same_shore {n m : Nat} (G : Graph n) (F : Fin m ↪ Fin n)
    (part : Fin m→Bool) (c : Bool) (h u : Nat)
    (common : 2*h+5≤(side part (!c)).card) (minimum : h+2≤u)
    (helpers : 6≤(retained (relation (G.induced F F.injective)) part c ((side part (!c)).card-h)).card) :
    Same (relation (G.induced F F.injective)) (retained (relation (G.induced F F.injective)) part c u) := by
  let H := relation (G.induced F F.injective)
  let A := retained H part c ((side part (!c)).card-h)
  let U := retained H part c u
  have subA : A⊆side part c := Finset.filter_subset _ _
  have subU : U⊆side part c := Finset.filter_subset _ _
  have pays (x : Fin m) (hx : x∈A) : (defects H part c x).card≤h := marked_loss H part c hx
  have floor (x : Fin m) (hx : x∈U) : h+2≤H.degreeIn (sideList part (!c)) x :=
    minimum.trans (Finset.mem_filter.mp hx).2
  intro x hx y hy ne len lo hi parity
  let j := len/2-1
  have exact : 2*(j+1)=len := by dsimp [j];omega
  exact exact ▸ C13Order47AuxiliaryRoutes.even H part c A subA h common pays (subU hx) (subU hy)
    ne (floor x hx) (floor y hy) j (by dsimp [j];omega) (by dsimp [j];omega)
    (by have room : 6≤A.card := helpers;dsimp [j];omega)

private theorem shore_limit {n m : Nat} (G : Graph n) (P Q : Rim G 5) (F : Fin m ↪ Fin n)
    (apart : Disjoint (Set.range P.vertices) (Set.range Q.vertices))
    (pc : Disjoint (Set.range P.vertices) (Set.range F)) (qc : Disjoint (Set.range Q.vertices) (Set.range F))
    (chain : Chain G m F [5,5]) (short : MissingShorterOdd G 5)
    (stable : StableCap (relation G) 20) (avoid : ¬G.ContainsCycle 13)
    (cut : count P Q=0)
    (part : Fin m→Bool) (c : Bool)
    (proper : ∀ x y,(relation (G.induced F F.injective)).Adj x y→part x≠part y)
    (h u : Nat) (common : 2*h+5≤(side part (!c)).card) (minimum : h+2≤u) :
    let H := relation (G.induced F F.injective)
    let a := (side part c).card
    let p := (weak H part c ((side part (!c)).card-h)).card
    let r := (weak H part c u).card
    (6≤a-p→a-r≤17) ∧
    (∑ x∈side part c,(charge P F x+charge Q F x))≤shoreBound a p r := by
  classical
  intro H a p r
  let U := retained H part c u
  let A := retained H part c ((side part (!c)).card-h)
  have uSize : U.card=a-r := retained_card H part c u
  have aSize : A.card=a-p := retained_card H part c _
  have ind (x : Fin m) (hx : x∈U) (y : Fin m) (hy : y∈U) :
      ¬H.Adj x y := independent H part proper c _ (Finset.mem_filter.mp hx).1 _ (Finset.mem_filter.mp hy).1
  have paths (room : 6≤a-p) : Same H U :=
    same_shore G F part c h u common minimum (aSize.symm ▸ room)
  refine ⟨fun room=>uSize ▸ C13Order49PureTwoEnvelope.stable_bound chain U stable short avoid (paths room) ind,?_⟩
  unfold shoreBound
  split
  · rename_i ready
    have countU : 17≤U.card := by rw [uSize,ready.2]
    have capP := C13Order49WeakPentagonContacts.charge_of_large G P Q F U apart pc qc short
      avoid (by omega) ind countU stable (paths ready.1)
    have capQ := C13Order49WeakPentagonContacts.charge_of_large G Q P F U apart.symm qc pc short
      avoid (by rw [C13RimCutContacts.symmetric,cut];decide) ind countU stable (paths ready.1)
    have fee := complement (side part c) U (Finset.filter_subset _ _)
      (fun x=>charge P F x+charge Q F x)
      (fun x _=>Nat.add_le_add (cap G P F short pc x) (cap G Q F short qc x))
    have rFit : r≤a := Finset.card_le_card (Finset.filter_subset _ _ : weak H part c u⊆side part c)
    have uSplit : (∑ x∈U,(charge P F x+charge Q F x))=(∑ x∈U,charge P F x)+(∑ x∈U,charge Q F x) :=
      Finset.sum_add_distrib
    rw [uSplit,uSize,show (side part c).card-(a-r)=r from Nat.sub_sub_self rFit] at fee
    omega
  exact ((thresholdContact% Erdos556External.C13Order48ThresholdContact.shoreCharge)
    G P Q F apart pc qc short avoid part c h u 0 common minimum (by omega) (by omega)).1

private theorem joined_budget {n m : Nat} (G : Graph n) (P Q : Rim G 5) (F : Fin m ↪ Fin n)
    (apart : Disjoint (Set.range P.vertices) (Set.range Q.vertices))
    (pc : Disjoint (Set.range P.vertices) (Set.range F)) (qc : Disjoint (Set.range Q.vertices) (Set.range F))
    (chain : Chain G m F [5,5]) (short : MissingShorterOdd G 5)
    (stable : StableCap (relation G) 20) (avoid : ¬G.ContainsCycle 13)
    (cut : count P Q=0)
    (part : Fin m→Bool) (c : Bool)
    (proper : ∀ x y,(relation (G.induced F F.injective)).Adj x y→part x≠part y)
    (h l u v : Nat) (hh : 2*h+5≤(side part (!c)).card) (ll : 2*l+5≤(side part c).card)
    (uu : h+2≤u) (vv : l+2≤v) :
    let H := relation (G.induced F F.injective)
    let a := (side part c).card
    let b := (side part (!c)).card
    let p := (weak H part c (b-h)).card
    let q := (weak H part (!c) (a-l)).card
    let r := (weak H part c u).card
    let s := (weak H part (!c) v).card
    Within a b h l u v p q →
      (¬(a-r=17 ∧ b-s=17)) ∧
      (∑ x,(charge P F x+charge Q F x))≤
        4*(r+s)+(if max (a-r) (b-s)=17 then 4 else 2*max (max (a-r) (b-s)) 2) := by
  classical
  intro H a b p q r s enabled
  let U := retained H part c u
  let V := retained H part (!c) v
  let A := retained H part c (b-h)
  let B := retained H part (!c) (a-l)
  have uSub : U⊆side part c := Finset.filter_subset _ _
  have vSub : V⊆side part (!c) := Finset.filter_subset _ _
  have uSize : U.card=a-r := retained_card H part c u
  have vSize : V.card=b-s := retained_card H part (!c) v
  have aSize : A.card=a-p := retained_card H part c (b-h)
  have bSize : B.card=b-q := retained_card H part (!c) (a-l)
  have aRoom : 6≤A.card := aSize.symm ▸ enabled.1
  have bRoom : 6≤B.card := bSize.symm ▸ enabled.2.1
  have sameU : Same H U := same_shore G F part c h u hh uu aRoom
  have sameV : Same H V := same_shore G F part (!c) l v
    (by simpa only [Bool.not_not] using ll) vv (by simpa only [Bool.not_not] using bRoom)
  have noU (x : Fin m) (hx : x∈U) (y : Fin m) (hy : y∈U) :
      ¬H.Adj x y := independent H part proper c _ (uSub hx) _ (uSub hy)
  have noV (x : Fin m) (hx : x∈V) (y : Fin m) (hy : y∈V) :
      ¬H.Adj x y := independent H part proper (!c) _ (vSub hx) _ (vSub hy)
  have capU := C13Order49PureTwoEnvelope.stable_bound chain U stable short avoid sameU noU
  have capV := C13Order49PureTwoEnvelope.stable_bound chain V stable short avoid sameV noV
  have odd {x y : Fin m} (hx : x∈U) (hy : y∈V) :
      ∀ w,3≤w→w≤11→w%2=1→Nonempty (H.SimplePath w x y) := by
    have uDeg : u≤H.degreeIn (sideList part (!c)) x := (Finset.mem_filter.mp hx).2
    have vDeg : v≤H.degreeIn (sideList part c) y := by simpa only [Bool.not_not] using (Finset.mem_filter.mp hy).2
    have uLoss (x : Fin m) (hx : x∈A) : (defects H part c x).card≤h := marked_loss H part c hx
    have vLoss (x : Fin m) (hx : x∈B) : (defects H part (!c) x).card≤l :=
      marked_loss H part (!c) (by simpa only [Bool.not_not] using hx)
    rcases enabled.2.2 with ⟨endRoom,common⟩|⟨endRoom,common⟩
    · exact C13Order48ThresholdRoutes.across_from H part c A (Finset.filter_subset _ _) h v uLoss
        common aRoom (by rw [aSize];exact endRoom) (uSub hx) (vSub hy) (uu.trans uDeg) vDeg
    intro length lo hi par
    obtain ⟨walk⟩ := C13Order48ThresholdRoutes.across_from H part (!c) B (Finset.filter_subset _ _) l u vLoss
      (by simpa only [Bool.not_not] using common) bRoom (by rw [bSize];exact endRoom)
      (vSub hy) (by simpa only [Bool.not_not] using uSub hx) (by simpa only [Bool.not_not] using vv.trans vDeg) uDeg length lo hi par
    exact ⟨walk.reverse⟩
  let f := charge P F
  let g := charge Q F
  have zeroP := no_coexistence U V f f (fun x hx y hy=>opposite_rim G P F pc avoid
    (fun w lo hi par=>odd hx hy w (by omega) hi par))
  have zeroQ := no_coexistence U V g g (fun x hx y hy=>opposite_rim G Q F qc avoid
    (fun w lo hi par=>odd hx hy w (by omega) hi par))
  have wholeU (size : 17≤U.card) :
      (0<(∑ x∈U,f x) ∧ (∑ x∈U,f x)≤2) ∧ (0<(∑ x∈U,g x) ∧ (∑ x∈U,g x)≤2) :=
    ⟨C13Order49WeakPentagonContacts.charge_of_large G P Q F U apart pc qc short avoid (by omega)
        noU size stable sameU,
      C13Order49WeakPentagonContacts.charge_of_large G Q P F U apart.symm qc pc short avoid
        (by rw [C13RimCutContacts.symmetric,cut];decide) noU size stable sameU⟩
  have wholeV (size : 17≤V.card) :
      (0<(∑ x∈V,f x) ∧ (∑ x∈V,f x)≤2) ∧ (0<(∑ x∈V,g x) ∧ (∑ x∈V,g x)≤2) :=
    ⟨C13Order49WeakPentagonContacts.charge_of_large G P Q F V apart pc qc short avoid (by omega)
        noV size stable sameV,
      C13Order49WeakPentagonContacts.charge_of_large G Q P F V apart.symm qc pc short avoid
        (by rw [C13RimCutContacts.symmetric,cut];decide) noV size stable sameV⟩
  have disjoint := opposite_disjoint part c uSub vSub
  have sizes : (U∪V).card=U.card+V.card := Finset.card_union_of_disjoint disjoint
  have baseBound := complement Finset.univ (U∪V) (Finset.subset_univ _) (fun x=>f x+g x)
    (fun x _=>Nat.add_le_add (cap G P F short pc x) (cap G Q F short qc x))
  have partition := C13BipartiteDefects.size_sum part c
  change a+b=m at partition
  rw [Finset.card_univ,Fintype.card_fin,sizes,Finset.sum_union disjoint] at baseBound
  have uSplit : (∑ x∈U,(f x+g x))=(∑ x∈U,f x)+(∑ x∈U,g x) := Finset.sum_add_distrib
  have vSplit : (∑ x∈V,(f x+g x))=(∑ x∈V,f x)+(∑ x∈V,g x) := Finset.sum_add_distrib
  rw [uSplit,vSplit] at baseBound
  change (∑ x,(f x+g x))≤
    ((∑ x∈U,f x)+(∑ x∈U,g x))+((∑ x∈V,f x)+(∑ x∈V,g x))+
    4*(m-(U.card+V.card)) at baseBound
  have rFit : r≤a := Finset.card_le_card (Finset.filter_subset _ _ : weak H part c u⊆side part c)
  have sFit : s≤b := Finset.card_le_card (Finset.filter_subset _ _ : weak H part (!c) v⊆side part (!c))
  have spent : m-(U.card+V.card)=r+s := by rw [uSize,vSize];omega
  rw [spent] at baseBound
  refine ⟨?_ , ?_⟩
  · rintro ⟨u17,v17⟩
    have l := (wholeU (uSize.symm ▸ u17.ge)).1.1
    have r := (wholeV (vSize.symm ▸ v17.ge)).1.1
    rcases zeroP with h|h <;> omega
  change (∑ x,(f x+g x))≤4*(r+s)+(if max (a-r) (b-s)=17 then 4 else 2*max (max (a-r) (b-s)) 2)
  by_cases maxi : max (a-r) (b-s)=17
  · rw [ite_eq_left maxi]
    rcases le_total (a-r) (b-s) with order|order
    · rw [max_eq_right order] at maxi
      have paid := wholeV (vSize.symm ▸ maxi.ge)
      have aZero : (∑ x∈U,f x)=0 := zeroP.resolve_right (Nat.ne_of_gt paid.1.1)
      have bZero : (∑ x∈U,g x)=0 := zeroQ.resolve_right (Nat.ne_of_gt paid.2.1)
      omega
    rw [max_eq_left order] at maxi
    have paid := wholeU (uSize.symm ▸ maxi.ge)
    have aZero : (∑ x∈V,f x)=0 := zeroP.resolve_left (Nat.ne_of_gt paid.1.1)
    have bZero : (∑ x∈V,g x)=0 := zeroQ.resolve_left (Nat.ne_of_gt paid.2.1)
    omega
  rw [ite_eq_right maxi]
  have fromU {x y : Fin m} (hx : x∈U) (hy : y∈U) (ne : x≠y) :
      C13TerminalPentagonAnchors.ReturnOptions H x y := .inl ⟨
    sameU x hx y hy ne 8 (by decide) (by decide) (by decide),
    sameU x hx y hy ne 10 (by decide) (by decide) (by decide)⟩
  have fromV {x y : Fin m} (hx : x∈V) (hy : y∈V) (ne : x≠y) :
      C13TerminalPentagonAnchors.ReturnOptions H x y := .inl ⟨
    sameV x hx y hy ne 8 (by decide) (by decide) (by decide),
    sameV x hx y hy ne 10 (by decide) (by decide) (by decide)⟩
  have pU := lone G P F short avoid pc U @fromU
  have qU := lone G Q F short avoid qc U @fromU
  have pV := lone G P F short avoid pc V @fromV
  have qV := lone G Q F short avoid qc V @fromV
  change (∑ x∈U,f x)≤max U.card 2 at pU
  change (∑ x∈U,g x)≤max U.card 2 at qU
  change (∑ x∈V,f x)≤max V.card 2 at pV
  change (∑ x∈V,g x)≤max V.card 2 at qV
  rw [uSize] at pU qU
  rw [vSize] at pV qV
  have uTop := Nat.le_max_left (a-r) (b-s)
  have vTop := Nat.le_max_right (a-r) (b-s)
  have goodU := max_le_max_right 2 uTop
  have goodV := max_le_max_right 2 vTop
  rcases zeroP with first|first <;> rcases zeroQ with second|second <;> omega

theorem account {n m : Nat} (G : Graph n) (P Q : Rim G 5) (F : Fin m ↪ Fin n)
    (apart : Disjoint (Set.range P.vertices) (Set.range Q.vertices))
    (pc : Disjoint (Set.range P.vertices) (Set.range F)) (qc : Disjoint (Set.range Q.vertices) (Set.range F))
    (short : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13)
    (part : Fin m→Bool) (c : Bool) (proper : ∀ x y,(relation (G.induced F F.injective)).Adj x y→part x≠part y)
    (chain : Chain G m F [5,5]) (stable : StableCap (relation G) 20)
    (cut : count P Q=0)
    (h l u v : Nat)
    (hh : 2*h+5≤(side part (!c)).card) (ll : 2*l+5≤(side part c).card)
    (uu : h+2≤u ∧ u≤(side part (!c)).card-h) (vv : l+2≤v ∧ v≤(side part c).card-l) :
    ∃ p q r s : Nat,
      let a := (side part c).card
      let b := (side part (!c)).card
      let d := a*b-(G.induced F F.injective).edgeCount
      r≤p ∧ s≤q ∧ p≤a ∧ q≤b ∧ Possible a b h l u v p q r s ∧
      max (max (cost b h u p r) (cost a l v q s))
        (cost b h u p r+cost a l v q s-p*q)≤d ∧
      (∑ x,(charge P F x+charge Q F x))≤cash a b h l u v p q r s := by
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
    exact (thresholdContact% Erdos556External.C13Order48ThresholdContact.paid_max) _ _ _ _ _ _ _ _ _ _ defD left right lo ro first second joint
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
  obtain ⟨leftCap,xCap⟩ := shore_limit G P Q F apart pc qc chain short stable avoid cut part c proper h u hh uu.1
  obtain ⟨rightCap,yCap⟩ := shore_limit G P Q F apart pc qc chain short stable avoid cut part (!c) proper l v
    (by simpa only [Bool.not_not] using ll) vv.1
  rw [Bool.not_not] at rightCap yCap
  have rowFees : (∑ x,(f x+g x))≤shoreBound a p r+shoreBound b q s :=
    by rw [whole]; exact Nat.add_le_add xCap yCap
  refine ⟨p,q,r,s,Finset.card_le_card rSub,Finset.card_le_card sSub,Finset.card_le_card dSub,
    Finset.card_le_card eSub,⟨leftCap,rightCap,?_⟩,budget,?_⟩
  · intro enabled both
    exact (joined_budget G P Q F apart pc qc chain short stable avoid cut part c proper
      h l u v hh ll uu.1 vv.1 enabled).1 both
  change (∑ x,(f x+g x))≤cash a b h l u v p q r s
  unfold cash
  by_cases enabled : Within a b h l u v p q
  · rw [ite_eq_left enabled]
    exact le_min rowFees ((joined_budget G P Q F apart pc qc chain short stable avoid cut part c proper
      h l u v hh ll uu.1 vv.1 enabled).2)
  rw [ite_eq_right enabled]
  exact rowFees

#print axioms account
end Erdos556External.C13Order49EmptyCutAccount
