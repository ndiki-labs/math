module
public meta import Lean.PrivateName
import all C13Order48ReadyNeighbors
import all C13Order45OppositeRoutes

/-! Christian Hissibini, private. Reserve the endpoints and route
between their usable neighbours in the actual terminal graph. -/
namespace Erdos556External.C13Order48ReservedRoutes

open RamseyC9 C13BipartiteDefects C13BipartiteThreePath C13PathsOnDisjointSets
open C13Order48ReadyNeighbors (usable auxilia usable_two auxilia_four auxilia_count)
set_option autoImplicit false
set_option maxRecDepth 16384

macro "reservedRow48%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13BipartiteDefects name.getId))
macro "reservedErase48%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13TerminalShoreRoutes name.getId))

private def masked {m : Nat} (H : Graph m) (S : Finset (Fin m)) : Graph m where
  Adj x y := H.Adj x y ∧ x∉S ∧ y∉S
  symmetric := fun h=>⟨H.symmetric h.1,h.2.2,h.2.1⟩
  loopless := fun x h=>H.loopless x h.1

private theorem degree {m : Nat} (H : Graph m) (S : Finset (Fin m)) (part : Fin m→Bool) (c : Bool)
    (x : Fin m) (clear : x∉S) :
    H.degreeIn (sideList part (!c)) x≤(masked H S).degreeIn (sideList part (!c)) x+S.card := by
  classical
  have same : neighbors (masked H S) part c x=neighbors H part c x\S := by
    ext y
    rw [neighbors_spec,Finset.mem_sdiff,neighbors_spec]
    constructor
    · rintro ⟨on,adj,safe,hy⟩
      exact ⟨⟨on,adj⟩,hy⟩
    rintro ⟨⟨on,adj⟩,hy⟩
    exact ⟨on,adj,clear,hy⟩
  have both := Finset.card_sdiff_add_card_inter (neighbors H part c x) S
  have right := Finset.card_le_card (Finset.inter_subset_right (s₁:=neighbors H part c x) (s₂:=S))
  have a := neighbors_card H part c x
  have b := neighbors_card (masked H S) part c x
  rw [same] at b
  omega

private theorem avoid_support {m k : Nat} (H : Graph m) (S : Finset (Fin m))
    {u v : Fin m} (P : (masked H S).SimplePath k u v) (positive : 0<k) :
    Nonempty (On H k u v {z | z∉S}) := by
  obtain ⟨vertex,injective,first,last,adjacent⟩ := P
  let Q : H.SimplePath k u v := ⟨vertex,injective,first,last,fun i=>(adjacent i).1⟩
  refine ⟨⟨Q,?_⟩⟩
  intro i
  change vertex i∉S
  induction i using Fin.lastCases with
  | last =>
    let j : Fin k := ⟨k-1,by omega⟩
    have eq : j.succ=Fin.last k := Fin.ext (by change k-1+1=k;omega)
    rw [←eq]
    exact (adjacent j).2.2
  | cast j => exact (adjacent j).2.1

private def single {m : Nat} (H : Graph m) (x : Fin m) : On H 0 x x {x} :=
  ⟨⟨fun _=>x,fun i j _=>Fin.ext (by have hi:=i.isLt;have hj:=j.isLt;change i.val=j.val;omega),rfl,rfl,fun i=>Fin.elim0 i⟩,fun _=>rfl⟩

private theorem attach {m k : Nat} (H : Graph m) {x y u v : Fin m} (ne : x≠y)
    (edge1 : H.Adj x u) (edge2 : H.Adj v y)
    (P : (masked H {x,y}).SimplePath k u v) (positive : 0<k) :
    Nonempty (H.SimplePath (k+2) x y) := by
  classical
  obtain ⟨Q⟩ := avoid_support H {x,y} P positive
  have left : Disjoint ({x} : Set (Fin m)) {z | z∉({x,y}:Finset (Fin m))} :=
    Set.disjoint_left.mpr (by intro z h safe;subst z;exact safe (by simp))
  have right : Disjoint (({x} : Set (Fin m)) ∪ {z | z∉({x,y}:Finset (Fin m))}) {y} :=
    Set.disjoint_left.mpr (by
      intro z hz atY
      change z=y at atY
      subst z
      rcases hz with s|s
      · exact ne (Set.mem_singleton_iff.mp s).symm
      exact s (by simp))
  let merged := connect (connect (single H x) Q left edge1) (single H y) right edge2
  have exact : 0+1+k+1+0=k+2 := by omega
  exact ⟨exact ▸ merged.path⟩

private theorem even_core {m j : Nat} (H : Graph m) (part : Fin m→Bool) (c : Bool)
    (big : 17≤(side part (!c)).card) (size : 17≤(side part c).card)
    (bill : (∑ v∈side part c,(defects H part c v).card)≤30)
    (S : Finset (Fin m)) (sSize : S.card≤2) {u v : Fin m}
    (hu : u∈usable H part c) (hv : v∈usable H part c) (ne : u≠v)
    (lu : u∉S) (lv : v∉S) (lo : 1≤j) (hi : j≤3) :
    Nonempty ((masked H S).SimplePath (2*(j+1)) u v) := by
  classical
  let A := auxilia H part c
  let P := ((A\S).erase u).erase v
  let b := (side part (!c)).card
  have enough : (side part c).card≤A.card+7 := auxilia_count H part c bill
  have cost : (A\S).card+(A∩S).card=A.card := Finset.card_sdiff_add_card_inter A S
  have lost := Finset.card_le_card (Finset.inter_subset_right (s₁:=A) (s₂:=S))
  have unerase := (reservedErase48% Erdos556External.C13TerminalShoreRoutes.erase_cost) (A\S) u
  have verase := (reservedErase48% Erdos556External.C13TerminalShoreRoutes.erase_cost) ((A\S).erase u) v
  change _≤P.card+1 at verase
  have needed : (A\S).card≤((A\S).erase u).card+1 := unerase
  have room : j≤P.card := by omega
  have info (x : Fin m) (hx : x∈P) : x∈A ∧ x∉S ∧ x≠u ∧ x≠v := by
    obtain ⟨hv,hx⟩ := Finset.mem_erase.mp hx
    obtain ⟨hu,hx⟩ := Finset.mem_erase.mp hx
    obtain ⟨a,s⟩ := Finset.mem_sdiff.mp hx
    exact ⟨a,s,hu,hv⟩
  have row (x : Fin m) (hx : x∈P) :
      b≤(masked H S).degreeIn (sideList part (!c)) x+5 := by
    have h : (defects H part c x).card≤3 := (Finset.mem_filter.mp (info x hx).1).2
    have r := (reservedRow48% Erdos556External.C13BipartiteDefects.row_total) H part c x
    change _+_=b at r
    have le := degree H S part c x (info x hx).2.1
    omega
  have uDeg : 7≤(masked H S).degreeIn (sideList part (!c)) u := by
    have d : 9≤H.degreeIn (sideList part (!c)) u := (Finset.mem_filter.mp hu).2
    have e := degree H S part c u lu
    omega
  have vDeg : 7≤(masked H S).degreeIn (sideList part (!c)) v := by
    have d : 9≤H.degreeIn (sideList part (!c)) v := (Finset.mem_filter.mp hv).2
    have e := degree H S part c v lv
    omega
  apply C13TerminalEvenRoutes.from_shore_pool (masked H S) part c j lo u v
    (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hv).1 ne P room
    (fun x hx=>(Finset.mem_filter.mp (info x hx).1).1) (fun x hx=>(info x hx).2.2)
  · intro x hx
    have h := row x hx
    change b+2≤_
    omega
  · intro x hx
    have h := row x hx
    change b+2≤_
    omega
  intro x hx y hy
  have h := row x hx
  have h' := row y hy
  change 17≤b at big
  change b+(j+1)≤_
  omega

private theorem odd_core {m j : Nat} (H : Graph m) (part : Fin m→Bool) (c : Bool)
    (big : 17≤(side part (!c)).card) (size : 17≤(side part c).card)
    (bill : (∑ v∈side part c,(defects H part c v).card)≤30)
    (otherBill : (∑ v∈side part (!c),(defects H part (!c) v).card)≤30)
    (S : Finset (Fin m)) (sSize : S.card≤2) {u v : Fin m}
    (hu : u∈usable H part c) (hv : v∈usable H part (!c))
    (lu : u∉S) (lv : v∉S) (hi : j≤3) :
    Nonempty ((masked H S).SimplePath (2*(j+1)+1) u v) := by
  classical
  let A := auxilia H part c
  let B := A∩neighbors H part (!c) v
  have BSize : 4≤B.card := by
    have h := auxilia_four H part (!c) (by simpa only [Bool.not_not] using size) otherBill hv
    simpa only [Bool.not_not] using h
  let C := (B\S).erase u
  have lost := Finset.card_le_card (Finset.inter_subset_right (s₁:=B) (s₂:=S))
  have count : (B\S).card+(B∩S).card=B.card := Finset.card_sdiff_add_card_inter B S
  have after : (B\S).card≤C.card+1 := (reservedErase48% Erdos556External.C13TerminalShoreRoutes.erase_cost) (B\S) u
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (by omega : 0<C.card)
  obtain ⟨zu,hz⟩ := Finset.mem_erase.mp hz
  obtain ⟨zB,zSafe⟩ := Finset.mem_sdiff.mp hz
  obtain ⟨zA,zV⟩ := Finset.mem_inter.mp zB
  have zv : (masked H S).Adj z v := ⟨H.symmetric (neighbors_spec.mp zV).2,zSafe,lv⟩
  let P := ((A\S).erase u).erase z
  have enough : (side part c).card≤A.card+7 := auxilia_count H part c bill
  have aCost : (A\S).card+(A∩S).card=A.card := Finset.card_sdiff_add_card_inter A S
  have aLost := Finset.card_le_card (Finset.inter_subset_right (s₁:=A) (s₂:=S))
  have unerase := (reservedErase48% Erdos556External.C13TerminalShoreRoutes.erase_cost) (A\S) u
  have zerase := (reservedErase48% Erdos556External.C13TerminalShoreRoutes.erase_cost) ((A\S).erase u) z
  change _≤P.card+1 at zerase
  have needed : (A\S).card≤((A\S).erase u).card+1 := unerase
  have room : j≤P.card := by omega
  have info (x : Fin m) (hx : x∈P) : x∈A ∧ x∉S ∧ x≠u ∧ x≠z := by
    obtain ⟨hz,hx⟩ := Finset.mem_erase.mp hx
    obtain ⟨hu,hx⟩ := Finset.mem_erase.mp hx
    obtain ⟨a,s⟩ := Finset.mem_sdiff.mp hx
    exact ⟨a,s,hu,hz⟩
  let b := (side part (!c)).card
  have row (x : Fin m) (hx : x∈A) (safe : x∉S) :
      b≤(masked H S).degreeIn (sideList part (!c)) x+5 := by
    have h : (defects H part c x).card≤3 := (Finset.mem_filter.mp hx).2
    have r := (reservedRow48% Erdos556External.C13BipartiteDefects.row_total) H part c x
    change _+_=b at r
    have le := degree H S part c x safe
    omega
  have zDeg := row z zA zSafe
  have uDeg : 7≤(masked H S).degreeIn (sideList part (!c)) u := by
    have d : 9≤H.degreeIn (sideList part (!c)) u := (Finset.mem_filter.mp hu).2
    have e := degree H S part c u lu
    omega
  apply C13FreshCommonNeighbours.from_shore_pool (masked H S) part c j u z v
    (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp zA).1 (Finset.mem_filter.mp hv).1 zu.symm
    zv P room (fun x hx=>(Finset.mem_filter.mp (info x hx).1).1) (fun x hx=>(info x hx).2.2)
  · change b+2≤_
    omega
  · intro w hw
    have h := row w (info w hw).1 (info w hw).2.1
    change b+2≤_
    omega
  · intro w hw
    have h := row w (info w hw).1 (info w hw).2.1
    change 17≤b at big
    change b+j+2≤_
    omega
  intro x hx y hy
  have h := row x (info x hx).1 (info x hx).2.1
  have h' := row y (info y hy).1 (info y hy).2.1
  change 17≤b at big
  change b+j+2≤_
  omega

theorem same_shore {m : Nat} (H : Graph m) (part : Fin m→Bool) (c : Bool)
    (_proper : ∀ x y,H.Adj x y→part x≠part y)
    (largeA : 17≤(side part c).card) (largeB : 17≤(side part (!c)).card)
    (dA : (∑ v∈side part c,(defects H part c v).card)≤30)
    (dB : (∑ v∈side part (!c),(defects H part (!c) v).card)≤30)
    {x y : Fin m} (hx : x∈side part c) (hy : y∈side part c) (ne : x≠y)
    (dx : 3≤H.degreeIn (sideList part (!c)) x) (dy : 3≤H.degreeIn (sideList part (!c)) y) :
    ∀ l,6≤l→l≤10→l%2=0→Nonempty (H.SimplePath l x y) := by
  classical
  let X := usable H part (!c)∩neighbors H part c x
  let Y := usable H part (!c)∩neighbors H part c y
  obtain ⟨u,hu⟩ := Finset.card_pos.mp (show 0<X.card from (by decide : 0<2).trans_le
    (usable_two H part c largeA largeB dA hx dx))
  have twoY : 2≤Y.card := usable_two H part c largeA largeB dA hy dy
  have extra := (reservedErase48% Erdos556External.C13TerminalShoreRoutes.erase_cost) Y u
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (by omega : 0<(Y.erase u).card)
  obtain ⟨vu,hv⟩ := Finset.mem_erase.mp hv
  obtain ⟨hu,edgeU⟩ := Finset.mem_inter.mp hu
  obtain ⟨hv,edgeV⟩ := Finset.mem_inter.mp hv
  let S : Finset (Fin m) := {x,y}
  have ro : S.card≤2 := by simp [S,ne]
  have apart (w : Fin m) (hw : w∈usable H part (!c)) : w∉S := by
    intro member
    have wb := (C13BipartiteDefects.member part (!c) w).mp (Finset.mem_filter.mp hw).1
    have left := (C13BipartiteDefects.member part c x).mp hx
    have right := (C13BipartiteDefects.member part c y).mp hy
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at member
    rcases member with rfl|rfl <;> cases c <;> simp_all
  intro l lo hi parity
  let j := l/2-2
  obtain ⟨P⟩ := even_core H part (!c) (by rwa [Bool.not_not]) largeB dB S ro hu hv vu.symm
    (apart u hu) (apart v hv) (show 1≤j by dsimp [j];omega) (show j≤3 by dsimp [j];omega)
  have length : 2*(j+1)+2=l := by dsimp [j];omega
  rw [←length]
  exact attach H ne (neighbors_spec.mp edgeU).2 (H.symmetric (neighbors_spec.mp edgeV).2) P (by omega)

theorem opposite_shores {m : Nat} (H : Graph m) (part : Fin m→Bool) (c : Bool)
    (largeA : 17≤(side part c).card) (largeB : 17≤(side part (!c)).card)
    (dA : (∑ v∈side part c,(defects H part c v).card)≤30)
    (dB : (∑ v∈side part (!c),(defects H part (!c) v).card)≤30)
    {x y : Fin m} (hx : x∈side part c) (hy : y∈side part (!c))
    (dx : 3≤H.degreeIn (sideList part (!c)) x) (dy : 3≤H.degreeIn (sideList part c) y) :
    ∀ l,5≤l→l≤11→l%2=1→Nonempty (H.SimplePath l x y) := by
  classical
  let X := usable H part (!c)∩neighbors H part c x
  let Y := usable H part c∩neighbors H part (!c) y
  have twoX : 2≤X.card := usable_two H part c largeA largeB dA hx dx
  have twoY : 2≤Y.card := by
    simpa only [Y,Bool.not_not] using usable_two H part (!c) largeB
      (by rwa [Bool.not_not]) dB hy (by rwa [Bool.not_not])
  have xErase := (reservedErase48% Erdos556External.C13TerminalShoreRoutes.erase_cost) X y
  have yErase := (reservedErase48% Erdos556External.C13TerminalShoreRoutes.erase_cost) Y x
  obtain ⟨u,hu⟩ := Finset.card_pos.mp (by omega : 0<(X.erase y).card)
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (by omega : 0<(Y.erase x).card)
  obtain ⟨uy,hu⟩ := Finset.mem_erase.mp hu
  obtain ⟨vx,hv⟩ := Finset.mem_erase.mp hv
  obtain ⟨hu,edgeU⟩ := Finset.mem_inter.mp hu
  obtain ⟨hv,edgeV⟩ := Finset.mem_inter.mp hv
  have edge1 := (neighbors_spec.mp edgeU).2
  have edge2 := (neighbors_spec.mp edgeV).2
  have ux : u≠x := fun e=>H.loopless x (e ▸ edge1)
  have vy : v≠y := fun e=>H.loopless y (e ▸ edge2)
  let S : Finset (Fin m) := {x,y}
  have ne : x≠y := by
    intro eq
    subst y
    exact (by
      have ha := (C13BipartiteDefects.member part c x).mp hx
      have hb := (C13BipartiteDefects.member part (!c) x).mp hy
      cases c <;> simp_all : False)
  have ro : S.card≤2 := by simp [S,ne]
  have uSafe : u∉S := by simp [S,ux,uy]
  have vSafe : v∉S := by simp [S,vx,vy]
  intro l lo hi parity
  let j := (l-5)/2
  obtain ⟨P⟩ := odd_core H part (!c) (by rwa [Bool.not_not]) largeB dB
    (by simpa only [Bool.not_not] using dA) S ro hu (by simpa only [Bool.not_not] using hv) uSafe vSafe
    (show j≤3 by dsimp [j];omega)
  have length : (2*(j+1)+1)+2=l := by dsimp [j];omega
  rw [←length]
  exact attach H ne edge1 (H.symmetric edge2) P (by omega)

#print axioms same_shore
#print axioms opposite_shores
end Erdos556External.C13Order48ReservedRoutes

