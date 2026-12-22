module
public meta import Lean.PrivateName
import all C13Order48ReservedRoutes

/-! Christian Hissibini, private. Reserve the possible degree-two vertex
without reindexing the terminal graph. All retained paths avoid it. -/
namespace Erdos556External.C13Order48PruneVertex

open RamseyC9 C13BipartiteDefects C13BipartiteThreePath C13PathsOnDisjointSets
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384

macro "prune48%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13Order48ReservedRoutes name.getId))
macro "pruneRow48%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13BipartiteDefects name.getId))
macro "pruneReturn48%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13TerminalShoreRoutes name.getId))

def prune {m : Nat} (H : Graph m) (w : Fin m) : Graph m :=
  (prune48% Erdos556External.C13Order48ReservedRoutes.masked) H {w}

theorem adj {m : Nat} (H : Graph m) (w x y : Fin m) :
    (prune H w).Adj x y ↔ H.Adj x y ∧ x≠w ∧ y≠w := by
  change (H.Adj x y ∧ x∉({w}:Finset (Fin m)) ∧ y∉({w}:Finset (Fin m))) ↔ _
  simp

theorem retained {m k : Nat} (H : Graph m) (w : Fin m) {x y : Fin m}
    (P : (prune H w).SimplePath k x y) (positive : 0<k) :
    Nonempty (On H k x y {z | z≠w}) := by
  obtain ⟨Q⟩ := (prune48% Erdos556External.C13Order48ReservedRoutes.avoid_support) H {w} P positive
  exact ⟨⟨Q.path,fun j=>by simpa only [Finset.mem_singleton] using Q.contained j⟩⟩

theorem ledger {m : Nat} (H : Graph m) (part : Fin m→Bool)
    (proper : ∀ x y,H.Adj x y→part x≠part y) (w : Fin m) :
    H.edgeCount=(prune H w).edgeCount+H.degreeIn (sideList part (!(part w))) w := by
  classical
  let c := part w
  let K := prune H w
  let S := side part c
  let W := S.erase w
  have hw : w∈S := (C13BipartiteDefects.member part c w).mpr rfl
  have properK : ∀ x y,K.Adj x y→part x≠part y := fun x y h=>proper x y ((adj H w x y).mp h).1
  have keep (x : Fin m) (hx : x∈W) : defects K part c x=defects H part c x := by
    ext y
    rw [defects_spec,defects_spec,adj]
    obtain ⟨ne,hx⟩ := Finset.mem_erase.mp hx
    constructor
    · rintro ⟨side,closed⟩
      refine ⟨side,fun edge=>closed ⟨edge,ne,?_⟩⟩
      intro same
      subst y
      exact proper x w edge ((C13BipartiteDefects.member part c x).mp hx)
    rintro ⟨side,no⟩
    exact ⟨side,fun edge=>no edge.1⟩
  have none : K.degreeIn (sideList part (!c)) w=0 := by
    have eq : neighbors K part c w=∅ := by
      ext y
      rw [neighbors_spec,adj]
      simp
    have count := neighbors_card K part c w
    rw [eq,Finset.card_empty] at count
    exact count.symm
  have wH := (pruneRow48% Erdos556External.C13BipartiteDefects.row_total) H part c w
  have wK := (pruneRow48% Erdos556External.C13BipartiteDefects.row_total) K part c w
  have agree : (∑ x∈W,(defects K part c x).card)=(∑ x∈W,(defects H part c x).card) :=
    Finset.sum_congr rfl (fun x hx=>congrArg Finset.card (keep x hx))
  have allH := oriented H part proper c
  have allK := oriented K part properK c
  have splitH := Finset.sum_erase_add S (fun x=>(defects H part c x).card) hw
  have splitK := Finset.sum_erase_add S (fun x=>(defects K part c x).card) hw
  change H.edgeCount+(∑ x∈S,(defects H part c x).card)=_ at allH
  change K.edgeCount+(∑ x∈S,(defects K part c x).card)=_ at allK
  change (∑ x∈W,(defects H part c x).card)+(defects H part c w).card=
    (∑ x∈S,(defects H part c x).card) at splitH
  change (∑ x∈W,(defects K part c x).card)+(defects K part c w).card=
    (∑ x∈S,(defects K part c x).card) at splitK
  change H.edgeCount=K.edgeCount+H.degreeIn (sideList part (!c)) w
  omega

theorem survivors {m : Nat} (H : Graph m) (part : Fin m→Bool)
    (proper : ∀ x y,H.Adj x y→part x≠part y)
    (sizes : ∀ c,18≤(side part c).card)
    (debt : ∀ c,(side part c).card*(side part (!c)).card-H.edgeCount≤28)
    (w : Fin m) (low : H.degreeIn (sideList part (!(part w))) w≤2) :
    (∀ c,(∑ x∈side part c,(defects (prune H w) part c x).card)≤30) ∧
    ∀ z,z≠w → 3≤(prune H w).degreeIn (sideList part (!(part z))) z := by
  classical
  let K := prune H w
  let c := part w
  have wc : w∈side part c := (C13BipartiteDefects.member part c w).mpr rfl
  have edge := ledger H part proper w
  have properK : ∀ x y,K.Adj x y→part x≠part y := fun x y h=>proper x y ((adj H w x y).mp h).1
  refine ⟨?_,?_⟩
  · intro s
    have before := oriented H part proper s
    have after := oriented K part properK s
    have budget := debt s
    change H.edgeCount=K.edgeCount+H.degreeIn (sideList part (!c)) w at edge
    change H.degreeIn (sideList part (!c)) w≤2 at low
    change (∑ x∈side part s,(defects K part s x).card)≤30
    omega
  intro z zw
  have before : 5≤H.degreeIn (sideList part (!(part z))) z := by
    by_contra! bad
    have wLoss := (pruneRow48% Erdos556External.C13BipartiteDefects.row_total) H part c w
    change H.degreeIn (sideList part (!(part w))) w+_=_ at wLoss
    have big := sizes (!c)
    have wCost : 16≤(defects H part c w).card := by omega
    have bills := debt c
    have decomp := oriented H part proper c
    by_cases zc : part z=c
    · have hz := (C13BipartiteDefects.member part c z).mpr zc
      rw [zc] at bad
      have row := (pruneRow48% Erdos556External.C13BipartiteDefects.row_total) H part c z
      have zCost : 14≤(defects H part c z).card := by omega
      have spent := Finset.single_le_sum (s:=(side part c).erase w)
        (fun x _=>Nat.zero_le (defects H part c x).card) (Finset.mem_erase.mpr ⟨zw,hz⟩)
      have split := Finset.sum_erase_add (side part c) (fun x=>(defects H part c x).card) wc
      omega
    have differs : ∀ a b : Bool,a≠b→a= !b := by decide +kernel
    have zOther : part z= !c := differs _ _ zc
    have hz := (C13BipartiteDefects.member part (!c) z).mpr zOther
    rw [zOther,Bool.not_not] at bad
    have row := (pruneRow48% Erdos556External.C13BipartiteDefects.row_total) H part (!c) z
    rw [Bool.not_not] at row
    have b := sizes c
    have zCost : 14≤(defects H part (!c) z).card := by omega
    have combined := C13DefectPacking.pays H part proper c {w} {z} ∅ ∅
      (Finset.singleton_subset_iff.mpr wc) (Finset.singleton_subset_iff.mpr hz)
      (Finset.empty_subset _) (Finset.empty_subset _) (by simp) (by simp) (by simp)
    simp only [Finset.sum_singleton,Finset.sum_empty,Finset.card_empty,Finset.card_singleton,
      Nat.zero_mul,Nat.one_mul,Nat.add_zero] at combined
    omega
  have lost := (prune48% Erdos556External.C13Order48ReservedRoutes.degree) H {w} part (part z) z
    (by simpa using zw)
  rw [Finset.card_singleton] at lost
  change _≤K.degreeIn (sideList part (!(part z))) z+1 at lost
  change 3≤K.degreeIn (sideList part (!(part z))) z
  omega

private theorem bothDefects {m : Nat} (H : Graph m) (part : Fin m→Bool) (c : Bool)
    (size : 18≤(side part c).card) (large : 18≤(side part (!c)).card)
    (w : Fin m) (bill : (∑ x∈side part c,(defects (prune H w) part c x).card)≤30)
    {x y : Fin m} (hx : x∈side part c) (hy : y∈side part c) (ne : x≠y)
    (xNew : x≠w) (yNew : y≠w) :
    (defects (prune H w) part c x).card+(defects (prune H w) part c y).card≤14 := by
  classical
  let K := prune H w
  let f (z : Fin m) := (defects K part c z).card
  let S := side part c
  let T := (S.erase x).erase y
  have hy' : y∈S.erase x := Finset.mem_erase.mpr ⟨ne.symm,hy⟩
  have eq := Finset.sum_erase_add S f hx
  have eq' := Finset.sum_erase_add (S.erase x) f hy'
  change (∑ z∈T,f z)+f y=_ at eq'
  change (∑ z∈S,f z)≤30 at bill
  change f x+f y≤14
  by_cases h : w∈S
  · have hW : w∈T := Finset.mem_erase.mpr ⟨yNew.symm,Finset.mem_erase.mpr ⟨xNew.symm,h⟩⟩
    have cost := Finset.single_le_sum (s:=T) (fun z _=>Nat.zero_le (f z)) hW
    have none : K.degreeIn (sideList part (!c)) w=0 := by
      have eq : neighbors K part c w=∅ := by ext z;rw [neighbors_spec,adj];simp
      have count := neighbors_card K part c w
      rw [eq,Finset.card_empty] at count
      exact count.symm
    have row := (pruneRow48% Erdos556External.C13BipartiteDefects.row_total) K part c w
    change _+f w=_ at row
    omega
  have wc : w∈side part (!c) := by
    have notSame : part w≠c := fun eq=>h ((C13BipartiteDefects.member part c w).mpr eq)
    apply (C13BipartiteDefects.member part (!c) w).mpr
    cases c <;> cases wf : part w <;> simp_all
  have one (z : Fin m) (_ : z∈T) : 1≤f z := by
    apply Finset.card_pos.mpr
    refine ⟨w,defects_spec.mpr ⟨wc,?_⟩⟩
    intro edge
    exact ((adj H w z w).mp edge).2.2 rfl
  have all := Finset.sum_le_sum (s:=T) one
  rw [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at all
  have countT : T.card=S.card-1-1 := by
    change ((S.erase x).erase y).card=_
    rw [Finset.card_erase_of_mem hy',Finset.card_erase_of_mem hx]
  change 18≤S.card at size
  omega

theorem short_same {m : Nat} (H : Graph m) (part : Fin m→Bool) (c : Bool)
    (size : 18≤(side part c).card) (large : 18≤(side part (!c)).card)
    (w : Fin m) (bill : (∑ x∈side part c,(defects (prune H w) part c x).card)≤30)
    {x y : Fin m} (hx : x∈side part c) (hy : y∈side part c) (ne : x≠y)
    (xNew : x≠w) (yNew : y≠w) (k : Nat) (l : 2≤k) (r : k≤4) (even : k%2=0) :
    Nonempty ((prune H w).SimplePath k x y) := by
  classical
  let K := prune H w
  let S := side part c
  let b := (side part (!c)).card
  have pair (u v : Fin m) (hu : u∈S) (hv : v∈S) (ne : u≠v)
      (uNew : u≠w) (vNew : v≠w) :
      b+2≤K.degreeIn (sideList part (!c)) u+K.degreeIn (sideList part (!c)) v := by
    have costs := bothDefects H part c size large w bill hu hv ne uNew vNew
    change (defects K part c u).card+(defects K part c v).card≤14 at costs
    have ru := (pruneRow48% Erdos556External.C13BipartiteDefects.row_total) K part c u
    have rv := (pruneRow48% Erdos556External.C13BipartiteDefects.row_total) K part c v
    change _+_=b at ru rv
    change 18≤b at large
    omega
  by_cases two : k=2
  · subst k
    have h := pair x y hx hy ne xNew yNew
    exact (pruneReturn48% Erdos556External.C13TerminalShoreRoutes.short_path) K part c x y ne (by omega)
  have four : k=4 := by omega
  subst k
  let R := S.filter (fun z=>(defects K part c z).card≤7)
  let B := S\R
  let A := (((R.erase w).erase x).erase y)
  have erase : ∀ (A : Finset (Fin m)) (z : Fin m),A.card≤(A.erase z).card+1 := by
    intro A z
    by_cases h : z∈A
    · rw [Finset.card_erase_of_mem h];omega
    rw [Finset.erase_eq_of_notMem h]
    omega
  have cost (z : Fin m) (hz : z∈B) : 8≤(defects K part c z).card := by
    obtain ⟨onS,h⟩ := Finset.mem_sdiff.mp hz
    by_contra! k
    exact h (Finset.mem_filter.mpr ⟨onS,by omega⟩)
  have sub : B⊆S := Finset.sdiff_subset
  have sum := (Finset.sum_le_sum (s:=B) cost).trans ((Finset.sum_le_sum_of_subset sub).trans bill)
  rw [Finset.sum_const,Nat.nsmul_eq_mul] at sum
  have both : B.card+R.card=S.card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have a1 := erase R w
  have a2 := erase (R.erase w) x
  have a3 : ((R.erase w).erase x).card≤A.card+1 := erase ((R.erase w).erase x) y
  have enough : 1≤A.card := by change 18≤S.card at size;omega
  have useful (u : Fin m) (hu : u∈A) : u∈R ∧ u≠w ∧ u≠x ∧ u≠y := by
    obtain ⟨hy,hu⟩ := Finset.mem_erase.mp hu
    obtain ⟨hx,hu⟩ := Finset.mem_erase.mp hu
    obtain ⟨hw,hu⟩ := Finset.mem_erase.mp hu
    exact ⟨hu,hw,hx,hy⟩
  have info (u : Fin m) (hu : u∈A) : u∈S ∧ u≠w ∧ u≠x ∧ u≠y :=
    ⟨(Finset.mem_filter.mp (useful u hu).1).1,(useful u hu).2⟩
  apply C13TerminalEvenRoutes.from_shore_pool K part c 1 (by decide) x y hx hy ne
    A enough (fun u hu=>(info u hu).1) (fun u hu=>(info u hu).2.2)
  · intro u hu
    obtain ⟨inS,uw,ux,_⟩ := info u hu
    exact pair x u hx inS ux.symm xNew uw
  · intro u hu
    obtain ⟨inS,uw,_,uy⟩ := info u hu
    exact pair u y inS hy uy uw yNew
  intro u hu v hv
  have smallU : (defects K part c u).card≤7 := (Finset.mem_filter.mp (useful u hu).1).2
  have smallV : (defects K part c v).card≤7 := (Finset.mem_filter.mp (useful v hv).1).2
  have ru := (pruneRow48% Erdos556External.C13BipartiteDefects.row_total) K part c u
  have rv := (pruneRow48% Erdos556External.C13BipartiteDefects.row_total) K part c v
  omega

#print axioms retained
#print axioms survivors
end Erdos556External.C13Order48PruneVertex

