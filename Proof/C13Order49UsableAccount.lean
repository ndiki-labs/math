module
public meta import Lean.PrivateName
import all C13Order49UsableCharges

/-! Count separately the defects paid by vertices with zero and with
one usable neighbour. The shore budgets may share only their rectangle. -/
namespace Erdos556External.C13Order49UsableAccount

open RamseyC12 C12RostaFrame C12RostaRed C13ShortestOddRim
open C13BipartiteDefects C13BipartiteThreePath C13Order49UsableNeighbors
open C13TerminalMarking (retained)
open C12ShortCircumference (relation edge_count)
open C13Order47AttachmentSums (charge)
open C13RimCutContacts (count)
open scoped BigOperators
set_option autoImplicit false

macro "accountRow49%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13BipartiteDefects name.getId))

def payment (a b u v : Nat) := a*u+(b-a)*v

def shoreCap (a u v : Nat) := max (4*u) (4*v+max (a-v) 4)

abbrev Need (a b D threshold k : Nat) (x : Nat) : Prop :=
  k≤x ∧ D<b-x+(a-threshold+1)*(x-k+1)

private theorem defect_bill {m : Nat} (J : RamseyC9.Graph m) (part : Fin m→Bool) (c : Bool)
    (A Z : Finset (Fin m)) (included : Z⊆A) (a b : Nat)
    (paidA : ∀ x∈A,a≤(defects J part c x).card)
    (paidZ : ∀ x∈Z,b≤(defects J part c x).card) :
    payment a b A.card Z.card≤∑ x∈A,(defects J part c x).card := by
  classical
  have each (x : Fin m) (hx : x∈A) :
      a+(if x∈Z then b-a else 0)≤(defects J part c x).card := by
    by_cases present : x∈Z
    · rw [if_pos present]
      have low := paidA x hx
      have high := paidZ x present
      omega
    simpa [present] using paidA x hx
  have combined := Finset.sum_le_sum each
  rw [Finset.sum_add_distrib,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_comm A.card,
      ←Finset.sum_filter] at combined
  have filtered : A.filter (fun x=>x∈Z)=Z := by
    ext x
    simp only [Finset.mem_filter]
    exact ⟨And.right,fun h=>⟨included h,h⟩⟩
  rw [filtered,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_comm Z.card] at combined
  exact combined

private theorem shore {n m : Nat} (G : Graph n) (P Q : Rim G 5) (F : Fin m ↪ Fin n)
    (apart : Disjoint (Set.range P.vertices) (Set.range Q.vertices))
    (pc : Disjoint (Set.range P.vertices) (Set.range F))
    (qc : Disjoint (Set.range Q.vertices) (Set.range F))
    (short : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13)
    (bridge : 0<count P Q) (part : Fin m→Bool) (c : Bool)
    (a b D threshold l z : Nat) (left : (side part c).card=a)
    (right : (side part (!c)).card=b) (big : a≤20) (aux : 13≤a)
    (thresholdFit : threshold≤a) (thresholdHigh : threshold≤13) (usable : a≤threshold+9)
    (stock : D/(a-12)+5≤b)
    (joint : ∀ d, d≤b → b<d+l → Need a b D threshold 2 d)
    (zero : ∀ d, d≤b → b<d+z → Need a b D threshold 1 d)
    (bill : (∑ x∈side part c,(defects (relation (G.induced F F.injective)) part c x).card)≤D)
    (otherBill : (∑ x∈side part (!c),(defects (relation (G.induced F F.injective)) part (!c) x).card)≤D) :
    ∃ A : Finset (Fin m), A⊆side part c ∧ ∃ s : Nat, s≤A.card ∧ s≤a-threshold ∧
      payment l z A.card s≤(∑ x∈A,(defects (relation (G.induced F F.injective)) part c x).card) ∧
      (∑ x∈side part c,(charge P F x+charge Q F x))≤shoreCap a A.card s := by
  classical
  let J := relation (G.induced F F.injective)
  let S := side part c
  let H := retained J part (!c) 13
  let U := S.filter (fun x=>1≤(usableNeighbors J part c threshold x).card)
  let B := S.filter (fun x=>2≤(usableNeighbors J part c threshold x).card)
  let A := S\B
  let Z := S\U
  have pool : 5≤H.card := pool_of_thirteen J part (!c) b a D 5 right
    (by simpa only [Bool.not_not] using left) otherBill aux stock
  have subsetB : B⊆U := by
    intro x hx
    obtain ⟨on,good⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨on,(by decide : 1≤2).trans good⟩
  have subsetU : U⊆S := Finset.filter_subset _ _
  have zSub : Z⊆A := Finset.sdiff_subset_sdiff (fun _ h=>h) subsetB
  have zCount : Z.card≤a-threshold := by
    obtain ⟨y,hy⟩ := Finset.card_pos.mp ((by decide : 0<5).trans_le pool)
    have yDeg : 13≤J.degreeIn (sideList part c) y := by
      have h := (Finset.mem_filter.mp hy).2
      simpa only [Bool.not_not] using h
    have onY := (Finset.mem_filter.mp hy).1
    have usableY : y∈retained J part (!c) threshold := by
      refine Finset.mem_filter.mpr ⟨onY,?_⟩
      simpa only [Bool.not_not] using (show threshold≤J.degreeIn (sideList part c) y by omega)
    have apart : Disjoint Z (neighbors J part (!c) y) := Finset.disjoint_left.mpr (by
      intro x hx adj
      obtain ⟨on,no⟩ := Finset.mem_sdiff.mp hx
      have edge := J.symmetric (neighbors_spec.mp adj).2
      have counted : y∈usableNeighbors J part c threshold x :=
        Finset.mem_inter.mpr ⟨usableY,neighbors_spec.mpr ⟨onY,edge⟩⟩
      exact no (Finset.mem_filter.mpr ⟨on,Finset.card_pos.mpr ⟨y,counted⟩⟩))
    have combined : Z∪neighbors J part (!c) y⊆S := Finset.union_subset Finset.sdiff_subset
      (fun x hx=>by simpa only [S,Bool.not_not] using (neighbors_spec.mp hx).1)
    have paid := Finset.card_le_card combined
    rw [Finset.card_union_of_disjoint apart,neighbors_card,Bool.not_not] at paid
    change _≤(side part c).card at paid
    omega
  have individual (k pay : Nat) (x : Fin m) (on : x∈S)
      (low : (usableNeighbors J part c threshold x).card<k)
      (pays : ∀ d,d≤b→b<d+pay→Need a b D threshold k d) :
      pay≤(defects J part c x).card := by
    let d := J.degreeIn (sideList part (!c)) x
    have row := (accountRow49% Erdos556External.C13BipartiteDefects.row_total) J part c x
    have exact : d+(defects J part c x).card=b := right ▸ row
    by_contra! loose
    obtain ⟨kFit,enough⟩ := pays d (by omega) (by omega)
    have larger := count_above J part c D threshold k x on bill (left.symm ▸ thresholdFit)
      kFit (by simpa only [left,right] using enough)
    omega
  have paidA (x : Fin m) (hx : x∈A) : l≤(defects J part c x).card := by
    obtain ⟨on,notGood⟩ := Finset.mem_sdiff.mp hx
    exact individual 2 l x on (Nat.lt_of_not_ge (fun yes=>notGood (Finset.mem_filter.mpr ⟨on,yes⟩))) joint
  have paidZ (x : Fin m) (hx : x∈Z) : z≤(defects J part c x).card := by
    obtain ⟨on,notGood⟩ := Finset.mem_sdiff.mp hx
    exact individual 1 z x on (Nat.lt_of_not_ge (fun yes=>notGood (Finset.mem_filter.mpr ⟨on,yes⟩))) zero
  have paths (x : Fin m) (hx : x∈B) (y : Fin m) (hy : y∈U) (xy : x≠y) :
      C13Order49UsableCharges.Returns J x y := by
    obtain ⟨onX,good⟩ := Finset.mem_filter.mp hx
    obtain ⟨onY,simple⟩ := Finset.mem_filter.mp hy
    intro k lo hi parity
    obtain ⟨path⟩ := good_and_simple J part c threshold (left.symm ▸ big) (left.symm ▸ usable)
      H pool (Finset.filter_subset _ _) (fun w hw=>by
        have wDegree := (Finset.mem_filter.mp hw).2
        simpa only [Bool.not_not] using wDegree)
      onY onX xy.symm simple good k lo hi parity
    exact ⟨path.reverse⟩
  have below := C13Order49UsableCharges.bound G P Q F apart pc qc short avoid bridge
      S U B subsetU subsetB paths
  have aSize := Finset.card_sdiff_of_subset (subsetB.trans subsetU)
  have zSize := Finset.card_sdiff_of_subset subsetU
  change A.card=S.card-B.card at aSize
  change Z.card=S.card-U.card at zSize
  have ua : U.card≤S.card := Finset.card_le_card subsetU
  have uEq : U.card=a-Z.card := by change S.card=a at left;omega
  have dz := defect_bill J part c A Z zSub l z paidA paidZ
  refine ⟨A,Finset.sdiff_subset,Z.card,Finset.card_le_card zSub,zCount,dz,?_⟩
  unfold shoreCap
  change (∑ x∈S,_ )≤_
  simpa only [←aSize,←zSize,←uEq] using below

theorem two_shores {n m : Nat} (G : Graph n) (P Q : Rim G 5) (F : Fin m ↪ Fin n)
    (apart : Disjoint (Set.range P.vertices) (Set.range Q.vertices))
    (pc : Disjoint (Set.range P.vertices) (Set.range F))
    (qc : Disjoint (Set.range Q.vertices) (Set.range F))
    (short : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13)
    (bridge : 0<count P Q) (part : Fin m→Bool) (c : Bool)
    (proper : ∀ x y,(relation (G.induced F F.injective)).Adj x y→part x≠part y)
    (left : (side part c).card=19) (right : (side part (!c)).card=20)
    (D l z r t : Nat) (limit : D≤111)
    (edges : 380≤(G.induced F F.injective).edgeCount+D)
    (la : ∀ d,d≤20→20<d+l→Need 19 20 D 10 2 d)
    (lz : ∀ d,d≤20→20<d+z→Need 19 20 D 10 1 d)
    (ra : ∀ d,d≤19→19<d+r→Need 20 19 D 11 2 d)
    (rz : ∀ d,d≤19→19<d+t→Need 20 19 D 11 1 d) :
    ∃ u v w e : Nat, u≤19 ∧ w≤20 ∧ v≤u ∧ e≤w ∧ v≤9 ∧ e≤9 ∧
      max (max (payment l z u v) (payment r t w e))
        (payment l z u v+payment r t w e-u*w)≤D ∧
      (∑ x,(charge P F x+charge Q F x))≤shoreCap 19 u v+shoreCap 20 w e := by
  classical
  let J := relation (G.induced F F.injective)
  let S := side part c
  let T := side part (!c)
  have eJ := edge_count (G.induced F F.injective)
  have s := oriented J part proper c
  have tSide := oriented J part proper (!c)
  rw [eJ,left,right] at s
  rw [eJ,Bool.not_not,left,right] at tSide
  have sBill : (∑ x∈S,(defects J part c x).card)≤D := by change _+_=380 at s; change _≤D; dsimp only [S]; omega
  have tBill : (∑ x∈T,(defects J part (!c) x).card)≤D := by change _+_=380 at tSide; change _≤D; dsimp only [T]; omega
  obtain ⟨U,uSide,v,vu,vNine,uBill,uCap⟩ :=
    shore G P Q F apart pc qc short avoid bridge part c 19 20 D 10 l z
      left right (by decide) (by decide) (by decide) (by decide) (by decide)
      (by omega) la lz sBill tBill
  obtain ⟨W,wSide,e,ew,eNine,wBill,wCap⟩ :=
    shore G P Q F apart pc qc short avoid bridge part (!c) 20 19 D 11 r t
      right (by simpa only [Bool.not_not] using left) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by omega) ra rz tBill
      (by simpa only [Bool.not_not] using sBill)
  have paid := C13DefectPacking.pays J part proper c U W ∅ ∅ uSide wSide
    (Finset.empty_subset _) (Finset.empty_subset _) (by simp) (by simp) (by simp)
  simp only [Finset.card_empty,Nat.zero_mul,Nat.add_zero,left,right] at paid
  rw [show J.edgeCount=(G.induced F F.injective).edgeCount from eJ] at paid
  change payment l z U.card v≤∑ x∈U,(defects J part c x).card at uBill
  change payment r t W.card e≤∑ y∈W,(defects J part (!c) y).card at wBill
  have uSum := uBill.trans (Finset.sum_le_sum_of_subset (f:=fun x=>(defects J part c x).card) uSide)
  have wSum := wBill.trans (Finset.sum_le_sum_of_subset (f:=fun x=>(defects J part (!c) x).card) wSide)
  have fit : max (max (payment l z U.card v) (payment r t W.card e))
      (payment l z U.card v+payment r t W.card e-U.card*W.card)≤D := by
    apply max_le (max_le (uSum.trans sBill) (wSum.trans tBill))
    omega
  have partition : S∪T=Finset.univ := by
    ext x
    change x∈side part c∪side part (!c) ↔ _
    rw [Finset.mem_union,member,member]
    cases part x <;> cases c <;> simp
  have separate : Disjoint S T := C13Order46ShoreRoutes.opposite_disjoint part c
    (Finset.Subset.refl S) (Finset.Subset.refl T)
  have total := Finset.sum_union (f:=fun x=>charge P F x+charge Q F x) separate
  rw [partition] at total
  refine ⟨U.card,v,W.card,e,?_ ,?_ ,vu,ew,vNine,eNine,fit,?_⟩
  · rw [←left]
    exact Finset.card_le_card uSide
  · rw [←right]
    exact Finset.card_le_card wSide
  exact total.le.trans (Nat.add_le_add uCap wCap)

#print axioms two_shores
end Erdos556External.C13Order49UsableAccount
