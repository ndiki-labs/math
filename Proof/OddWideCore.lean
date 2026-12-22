module
public meta import Lean.PrivateName
import all OddWideCounts
import all OddWideLayer
import all OddTightBlocks
import all SmallStableCap
import all OddWideBip
import all Erdos556External.AdaptiveCutCaps
import all Erdos556External.ActualSeparatorBudget
import all Erdos556External.InitialCoreConnectivity
import all C13TriangleBook
import all OddContactStrong
import all OddSmallOne
import all OddSmallThree
import all Erdos556.RamseyBridge
import all ShortBicycleGrowth
import all Erdos556External.BicycleLengthBound

namespace Erdos556External.OddWideFront
open Erdos556 RamseyC9 OddWideShore OddWidePair OddTightBlocks ExteriorBlockReduction
open OddWideFee (Limit cap shores)
open OddWideLayer (useful)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 32768

variable {m : Nat}
variable {colour : Erdos556.EdgeColouring (8*m+1)} {sym : ∀ x y,colour x y=colour y x}
  {c : Fin 3} {G : Graph (8*m+1)}

theorem stable (lo : 10≤m) (colour : Erdos556.EdgeColouring (8*m+1)) (sym : ∀ x y,colour x y=colour y x)
    (c : Fin 3) (no : ¬MonochromaticCycle (2*m+1) colour)
    (L : List (V m)) (nd : L.Nodup)
    (clear : ∀ x∈L,∀ y∈L,x≠y→colour x y≠c) : L.length≤4*m-4 := by
  have colours : ∀ a:Fin 3,∃ b d : Fin 3,a≠b ∧ a≠d ∧ b≠d:=by decide
  obtain ⟨g,b,cg,cb,gb⟩:=colours c
  exact SmallStableCap.stable_cap (by omega : 7≤m) (by omega)
    colour sym c g b cg cb gb no L nd clear

theorem absent (no : ¬MonochromaticCycle (2*m+1) colour) :
    ¬ContainsExact (colourGraph colour sym c) (2*m+1) := by
  rintro ⟨C,once,rim⟩
  exact no ⟨C,once,c,fun i=>(rim i).2⟩

theorem from_block (lo : 10≤m) (hi : m≤15) (lim : Limit m)
    (dense : useful m≤(colourGraph colour sym c).edgeCount) (no : ¬MonochromaticCycle (2*m+1) colour)
    (T : VertexSubset (8*m+1)) (big : 6*m-1≤T.order)
    (balance : (colourGraph colour sym c).edgeCount ≤
      ((colourGraph colour sym c).induced T.vertex).edgeCount + cost m T.order)
    (anchors : Anchored (colourGraph colour sym c) T)
    (bip : ((colourGraph colour sym c).induced T.vertex).Bipartite) :
    Nonempty (Cut (colourGraph colour sym c)) ∧ (colourGraph colour sym c).edgeCount≤budget m := by
  classical
  let H:=colourGraph colour sym c
  obtain ⟨part,proper⟩:=bip
  let L:=(List.finRange T.order).map T.vertex
  let side (i : Bool):=L.toFinset.filter (fun x=>∃ j,T.vertex j=x ∧ part j=i)
  have mem (x) (i) : x∈side i ↔ ∃ j,T.vertex j=x ∧ part j=i := by
    refine ⟨fun h=>(Finset.mem_filter.mp h).2,fun h=>Finset.mem_filter.mpr ⟨?_,h⟩⟩
    obtain ⟨j,e,_⟩:=h
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨j,List.mem_finRange _,e⟩)
  have independent (i) : Free H (side i) := by
    intro x hx y hy e
    obtain ⟨a,rfl,h⟩:=(mem _ _).mp hx
    obtain ⟨b,rfl,k⟩:=(mem _ _).mp hy
    exact proper a b e (h.trans k.symm)
  let A:=side false
  let B:=side true
  let E:=L.toFinsetᶜ
  have sep : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨a,h1,h2⟩:=(mem _ _).mp hx
    obtain ⟨b,k1,k2⟩:=(mem _ _).mp hy
    have same:=T.injective (h1.trans k1.symm)
    have diff:=h2.symm.trans ((congrArg part same).trans k2)
    contradiction
  have cover : A∪B=L.toFinset := by
    ext x
    constructor
    · intro h
      exact (Finset.mem_union.mp h).elim (fun u=>(Finset.mem_filter.mp u).1)
        (fun u=>(Finset.mem_filter.mp u).1)
    intro h
    obtain ⟨j,_,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp h)
    cases hp:part j
    · exact Finset.mem_union_left _ ((mem _ _).mpr ⟨j,rfl,hp⟩)
    exact Finset.mem_union_right _ ((mem _ _).mpr ⟨j,rfl,hp⟩)
  have inside {x} (h:x∈A∪B) : x∈L :=List.mem_toFinset.mp (cover ▸ h)
  have out {x} (h:x∈E) : x∉L :=fun u=>Finset.mem_compl.mp h (List.mem_toFinset.mpr u)
  have nd : L.Nodup:=(List.nodup_finRange _).map T.injective
  have size : A.card+B.card=T.order := by
    rw [← Finset.card_union_of_disjoint sep,cover,List.toFinset_card_of_nodup nd]
    simp [L]
  obtain ⟨f,edges,touch⟩:=anchors
  have F : Frame H A B E f := {
    left:=independent false
    right:=independent true
    sep:=sep
    off:=by rw [cover];exact disjoint_compl_right
    total:=by
      rw [← Finset.card_union_of_disjoint sep,cover]
      simp [E,V]
    anchored:=fun x hx y hy e=>edges x (out hx) y (out hy) e
    touch:=fun x hx y hy e=>touch x (out hx) y (inside hy) e
    stable:=by
      intro U free
      have estimate:=stable lo colour sym c no U.toList U.nodup_toList (by
        intro x hx y hy ne e
        exact free _ (Finset.mem_toList.mp hx) _ (Finset.mem_toList.mp hy) ⟨ne,e⟩)
      rwa [Finset.length_toList] at estimate
    clear:=clear (by omega) no }
  have partEq : (A∪B).toList.Perm L := by
    rw [cover]
    exact (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) nd).mpr (by simp)
  have costBound : H.edgeCount≤H.edgeCountIn (A∪B).toList+cost m (A.card+B.card) := by
    rw [size,H.edgeCountIn_perm partEq]
    rw [← (H.induced T.vertex).edgeCountIn_finRange,H.edgeCountIn_induced] at balance
    exact balance
  have amount:=cap lo hi lim (absent no) F (by omega) costBound
  have side:=shores F costBound (by
    intro last
    have val : useful m=2399 := by rw [last];rfl
    rw [val] at dense
    exact dense)
  have top : edgeLimit m (A.card+B.card)≤budget m := by
    unfold edgeLimit budget;split_ifs <;>omega
  exact ⟨⟨⟨A,B,F.left,F.right,F.sep,by omega,side.1,side.2,amount⟩⟩,by omega⟩

def Useful (H : Graph (8*m+1)) : Prop := useful m≤H.edgeCount ∧
    ∃ T : VertexSubset (8*m+1),6*m-1≤T.order ∧ (H.induced T.vertex).IsTwoConnected ∧
      ¬(H.induced T.vertex).Bipartite

macro "colourWideCountFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `RamseyC9.ColourGraphs name.getId))

private def wideCount (colour : Erdos556.EdgeColouring (8*m+1)) (c : Fin 3) : Nat :=
  ((edgePairs (8*m+1)).map fun edge=>colour edge.1 edge.2).count c

private theorem edges (lo : 10≤m) (hi : m≤15) :
    (edgePairs (8*m+1)).length=4*m*(8*m+1) := by
  have h : m=10 ∨ m=11 ∨ m=12 ∨ m=13 ∨ m=14 ∨ m=15 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

private theorem bounds (lo : 10≤m) (hi : m≤15) :
    floor m≤useful m ∧ useful m≤budget m ∧
    budget m+2*(useful m-1)<4*m*(8*m+1) ∧ 3*(need m-1)<2*(4*m*(8*m+1)) := by
  have h : m=10 ∨ m=11 ∨ m=12 ∨ m=13 ∨ m=14 ∨ m=15 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

private theorem count_correct (colour : Erdos556.EdgeColouring (8*m+1))
    (symm : ∀ u v,colour u v=colour v u) (c : Fin 3) :
    (colourGraph colour symm c).edgeCount=wideCount colour c := by
  classical
  unfold Graph.edgeCount wideCount
  rw [List.count_eq_countP,List.countP_map]
  apply List.countP_congr
  intro edge member
  simp [colourGraph,Fin.ne_of_lt (edgePairs_lt_of_mem member)]


theorem select (lo : 10≤m) (hi : m≤15) (lim : Limit m) (colour : Erdos556.EdgeColouring (8*m+1))
    (sym : ∀ x y,colour x y=colour y x) (no : ¬MonochromaticCycle (2*m+1) colour) :
    ∃ c,Useful (colourGraph colour sym c) := by
  classical
  by_contra! failed
  let H:=colourGraph colour sym
  obtain ⟨low,medium,large,paired⟩:=bounds lo hi
  have branch (c : Fin 3) (above : useful m≤(H c).edgeCount) :
      Nonempty (Cut (H c)) ∧ (H c).edgeCount≤budget m := by
    obtain ⟨T,big,two,fee,anchors⟩:=OddTightBlocks.large lo hi (G:=H c) (by omega) (absent no)
    have enough : 6*m-1≤T.order := by unfold width at big;split_ifs at big<;>omega
    have bip : ((H c).induced T.vertex).Bipartite :=
      Classical.byContradiction (fun neg=>failed c ⟨above,T,enough,two,neg⟩)
    exact from_block lo hi lim above no T enough fee anchors bip
  have upper (c : Fin 3) : (H c).edgeCount≤budget m := by
    by_cases low : useful m≤(H c).edgeCount
    · exact (branch c low).2
    omega
  have pair (c d : Fin 3) (cd : c≠d) (total : need m≤(H c).edgeCount+(H d).edgeCount)
      (l : useful m≤(H c).edgeCount) (r : useful m≤(H d).edgeCount) : False := by
    obtain ⟨L⟩:=(branch c l).1
    obtain ⟨R⟩:=(branch d r).1
    exact incompatible lo hi cd no L R total
  have total := (colourWideCountFact% RamseyC9.count_colours)
    ((edgePairs (8*m+1)).map fun edge=>colour edge.1 edge.2)
  rw [List.length_map,edges lo hi] at total
  change wideCount colour 0+wideCount colour 1+wideCount colour 2=4*m*(8*m+1) at total
  rw [←count_correct colour sym,←count_correct colour sym,←count_correct colour sym] at total
  change (H 0).edgeCount+(H 1).edgeCount+(H 2).edgeCount=4*m*(8*m+1) at total
  have a:=upper 0
  have b:=upper 1
  have c:=upper 2
  by_cases x : (H 0).edgeCount≤(H 1).edgeCount ∧ (H 0).edgeCount≤(H 2).edgeCount
  · exact pair 1 2 (by decide) (by omega) (by omega) (by omega)
  by_cases y : (H 1).edgeCount≤(H 2).edgeCount
  · exact pair 0 2 (by decide) (by omega) (by omega) (by omega)
  exact pair 0 1 (by decide) (by omega) (by omega) (by omega)

#print axioms from_block
#print axioms select
end Erdos556External.OddWideFront

/-! Least-order dense subgraph of the selected colour. -/
namespace Erdos556External.OddWideDense
open Erdos556 RamseyC9 SimpleGraph OddWideLayer ActualSeparatorBudget
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 20000

open OddWideProfile (floor cap links facts)
variable {m : Nat}

theorem full (lo : 10≤m) (hi : m≤15) : cap m (8*m+1)<useful m := by
  have h : m=10 ∨ m=11 ∨ m=12 ∨ m=13 ∨ m=14 ∨ m=15 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

structure Core (G : Graph (8*m+1)) where
  vertices : List (Fin (8*m+1))
  once : vertices.Nodup
  lower : 4*m+1≤vertices.length
  upper : vertices.length≤8*m+1
  proper : ∀ xs : List (Fin (8*m+1)),xs.Nodup → xs.length<vertices.length →
    G.edgeCountIn xs≤cap m xs.length
  dense : cap m vertices.length<G.edgeCountIn vertices
  minimum : ∀ v∈vertices,floor m vertices.length≤G.degreeIn vertices v

variable {colour : Erdos556.EdgeColouring (8*m+1)} {sym : ∀ x y,colour x y=colour y x} {blue : Fin 3}
  {G : Graph (8*m+1)}

theorem recruit (lo : 10≤m) (hi : m≤15) (lim : OddWideFee.Limit m) (colour : Erdos556.EdgeColouring (8*m+1)) (sym : ∀ x y,colour x y=colour y x)
    (absent : ¬MonochromaticCycle (2*m+1) colour) :
    ∃ blue,Nonempty (Data colour sym blue) ∧ Nonempty (Core (colourGraph colour sym blue)) := by
  classical
  obtain ⟨c,dense,T,big,two,nonbip⟩:=OddWideFront.select lo hi lim colour sym absent
  let H:=colourGraph colour sym c
  let D : Data colour sym c := {
    absent:=absent
    stable:=OddWideFront.stable lo colour sym c absent
    lo:=lo
    hi:=hi
    dense:=dense
    n:=T.order
    large:=big
    B:=H.induced T.vertex
    two:=two
    nonbip:=nonbip
    embed:=⟨T.vertex,T.injective⟩
    subgraph:=fun _ _ e=>e.2 }
  let P (s : Nat) := ∃ L : List (Fin (8*m+1)),L.Nodup ∧ L.length=s ∧ cap m s<H.edgeCountIn L
  have good : ∃ s,P s := by
    refine ⟨8*m+1,List.finRange (8*m+1),List.nodup_finRange _,List.length_finRange,?_⟩
    rw [Graph.edgeCountIn_finRange]
    exact Nat.lt_of_lt_of_le (full lo hi) dense
  obtain ⟨L,distinct,len,dense⟩:=Nat.find_spec good
  rw [←len] at dense
  have proper (xs : List (Fin (8*m+1))) (nd : xs.Nodup) (less : xs.length<L.length) :
      H.edgeCountIn xs≤cap m xs.length := by
    by_contra! excess
    exact Nat.find_min good (show xs.length<Nat.find good by omega) ⟨xs,nd,rfl,excess⟩
  have low : 4*m+1≤L.length := by
    by_contra! small
    have fee : cap m L.length=AdaptiveCutCaps.cap m 0 L.length :=
      OddWideProfile.small lo hi ⟨L.length,by omega⟩
    rw [fee] at dense
    exact Nat.not_lt_of_ge (AdaptiveCutCaps.actual_small_cap (m:=m) (C:=0) (by omega)
      colour sym c absent L distinct (by omega)) dense
  have high : L.length≤8*m+1 := by
    have := distinct.length_le_of_subset
      (show L⊆List.finRange (8*m+1) from fun _ _=>List.mem_finRange _)
    simpa using this
  have stock (x) (mem : x∈L) : floor m L.length≤H.degreeIn L x := by
    have sz : (L.erase x).length=L.length-1 := List.length_erase_of_mem mem
    have bound:=proper (L.erase x) (distinct.erase x) (by omega)
    rw [sz] at bound
    have split:=H.edgeCountIn_erase mem
    have add:=(facts lo hi low high).1
    omega
  exact ⟨c,⟨D⟩,⟨⟨L,distinct,low,high,proper,dense,stock⟩⟩⟩

theorem nonbip (D : Data colour sym blue) (K : Core (colourGraph colour sym blue))
    (part : {v : Fin (8*m+1) // v∈K.vertices}→Bool)
    (proper : ∀ x y : {v : Fin (8*m+1) // v∈K.vertices},
      (colourGraph colour sym blue).Adj x.val y.val → part x≠part y) : False := by
  let s:=K.vertices.length
  have low : 4*m+1≤s:=K.lower
  have high : s≤8*m+1:=K.upper
  have small : s≤8*m-8 := by
    let A := ActualInitialPaths.sides K.vertices part
    have side (i : Bool) : (A i).length≤4*m-4 := by
      apply D.stable _ (ActualInitialPaths.sides_distinct _ K.once _ _)
      intro x hx y hy diff edge
      obtain ⟨a,left⟩:=(ActualInitialPaths.mem_sides _ _ _ _).mp hx
      obtain ⟨b,right⟩:=(ActualInitialPaths.mem_sides _ _ _ _).mp hy
      exact proper ⟨x,a⟩ ⟨y,b⟩ ⟨diff,edge⟩ (left.trans right.symm)
    have sizes : (A false).length+(A true).length=s := by
      rw [←List.length_append]
      exact ActualInitialPaths.sides_length _ _
    have left:=side false
    have right:=side true
    omega
  have profile:=facts D.lo D.hi low high
  have density : cap m s+1≤(colourGraph colour sym blue).edgeCountIn K.vertices := K.dense
  have minimumCredit : 3≤OddWideProfile.credit m := by unfold OddWideProfile.credit;split_ifs <;>omega
  refine OddWideBip.excluded D K.once part proper (floor m s) profile.2.1 K.lower
    ((Nat.add_le_add_left minimumCredit s).trans profile.2.2.1) K.minimum ?_
  intro p base top
  exact (OddWideProfile.area D.lo D.hi low small base top).trans_le (Nat.add_le_add_right density _)

private theorem raw (G : Graph (8*m+1)) (host A S B : List (Fin (8*m+1)))
    (shape : (A++S++B).Perm host) (none : ∀ x∈A,∀ y∈B,¬G.Adj x y) :
    G.edgeCountIn host≤G.edgeCountIn A+A.length*S.length+G.edgeCountIn (S++B) := by
  have eq := G.edgeCountIn_perm shape
  rw [List.append_assoc,G.edgeCountIn_append] at eq
  have rows := CutEdgeBudget.row_sum_le A (G.degreeIn (S++B)) S.length (by
    intro x hx
    rw [G.degreeIn_append,CutEdgeBudget.degree_zero G B x (none x hx),Nat.add_zero]
    exact List.countP_le_length)
  omega

theorem connectivity (lo : 10≤m) (hi : m≤15) (K : Core G) :
    ∀ D : Set {v : Fin (8*m+1) // v∈K.vertices}, D.ncard<links m →
      (((InitialCoreConnectivity.actualGraph G).induce {v|v∈K.vertices}).induce Dᶜ).Connected := by
  have low:=K.lower
  have high:=K.upper
  have width : links m≤11 := by unfold links;split_ifs <;>omega
  apply InitialCoreConnectivity.connectedAfterDeletion_onFamily (InitialCoreConnectivity.actualGraph G)
    K.vertices K.once (by omega)
  intro S A B few part first last cross
  have none : ∀ x∈A,∀ y∈B,¬G.Adj x y:=cross
  have swapped : (B++S++A).Perm K.vertices := by
    have s1 : (B++S++A).Perm (A++(B++S)):=List.perm_append_comm
    have s2 : (B++S).Perm (S++B):=List.perm_append_comm
    exact (show (B++S++A).Perm (A++S++B) by
      simpa only [List.append_assoc] using s1.trans (s2.append_left A)).trans part
  have reverse (y) (hy : y∈B) (x) (hx : x∈A) (e : G.Adj y x) : False :=
    none x hx y hy (G.symmetric e)
  obtain ⟨x,hx⟩:=List.exists_mem_of_ne_nil A first
  obtain ⟨y,hy⟩:=List.exists_mem_of_ne_nil B last
  have xIn := part.subset (List.mem_append_left _ (List.mem_append_left _ hx))
  have yIn := part.subset (List.mem_append_right _ hy)
  have left := side_order_of_actual_degree G _ _ _ _ part none x hx (K.minimum x xIn)
  have right := side_order_of_actual_degree G _ _ _ _ swapped reverse y hy (K.minimum y yIn)
  have size:=part.length_eq
  simp only [List.length_append] at size
  have posa:=List.length_pos_of_mem hx
  have posb:=List.length_pos_of_mem hy
  have split : B.length=K.vertices.length-S.length-A.length := by omega
  have bound := K.proper
  have nd:=part.nodup_iff.mpr K.once
  have nleft:=(List.nodup_append.mp nd).1
  have nright:=(List.nodup_append.mp (swapped.nodup_iff.mpr K.once)).1
  have leftCap:=bound (A++S) nleft (by rw [List.length_append];omega)
  have rightCap:=bound (S++B) (List.perm_append_comm.nodup_iff.mp nright) (by rw [List.length_append];omega)
  have rightCap':=bound (B++S) nright (by rw [List.length_append];omega)
  have leftCap':=bound (S++A) (List.perm_append_comm.nodup_iff.mp nleft) (by rw [List.length_append];omega)
  have aCap:=bound A (List.nodup_append.mp nleft).1 (by omega)
  have bCap:=bound B (List.nodup_append.mp nright).1 (by omega)
  simp only [List.length_append] at leftCap rightCap leftCap' rightCap'
  rw [Nat.add_comm S.length A.length] at leftCap'
  have direct := host_edge_budget G _ _ _ _ part none
  have forward := raw G _ _ _ _ part none
  have reverseDirect := host_edge_budget G _ _ _ _ swapped reverse
  have backward := raw G _ _ _ _ swapped reverse
  have dense:=K.dense
  by_cases smaller : A.length≤B.length
  · have due:=OddWideProfile.cut lo hi low high few (a:=A.length) (by omega) left
    rw [show K.vertices.length-A.length=S.length+B.length by omega] at due
    rw [Nat.add_comm S.length B.length] at rightCap
    rw [Nat.add_comm S.length B.length] at due
    omega
  have due:=OddWideProfile.cut lo hi low high few (a:=B.length) (by omega) right
  rw [show K.vertices.length-B.length=A.length+S.length by omega] at due
  omega

theorem frontier (lo : 10≤m) (hi : m≤15) (lim : OddWideFee.Limit m) (colour : Erdos556.EdgeColouring (8*m+1)) (sym : ∀ x y,colour x y=colour y x)
    (absent : ¬MonochromaticCycle (2*m+1) colour) :
    ∃ blue,∃ K : Core (colourGraph colour sym blue),
      (¬∃ part : {v : Fin (8*m+1) // v∈K.vertices}→Bool,∀ x y : {v : Fin (8*m+1) // v∈K.vertices},
        (colourGraph colour sym blue).Adj x.val y.val → part x≠part y) ∧
      ∀ D : Set {v : Fin (8*m+1) // v∈K.vertices}, D.ncard<links m →
        (((InitialCoreConnectivity.actualGraph (colourGraph colour sym blue)).induce
           {v|v∈K.vertices}).induce Dᶜ).Connected := by
  obtain ⟨blue,⟨D⟩,⟨K⟩⟩:=recruit lo hi lim colour sym absent
  exact ⟨blue,K,fun ⟨part,proper⟩=>nonbip D K part proper,connectivity lo hi K⟩

#print axioms frontier
end Erdos556External.OddWideDense

namespace Erdos556External.OddWideTriangle
open Erdos556 RamseyC9 OddWideDense OddContactPath
open ActualOddBase ActualCoreComponents
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 32768

open OddWideProfile (cap floor links facts)
variable {m : Nat} {G : Graph (8*m+1)} {c : Nat}

private theorem rows (lo : 10≤m) (hi : m≤15) :
    ∀ u : Fin (4*m+1), ∀ v : Fin m,
      let s:=4*m+1+u.val
      let c:=2*v.val+1
      let d:=floor m s
      let base:=cap m (s-c)+((c-1)*(c-1)/4+1)
      5≤c →
      (c≤15 → base+OddContactBound.cost c d (s-c)≤cap m s) ∧
      (17≤c → c%4=1 → base+(c/4)*(s-c)≤cap m s+OddSmallOne.gain c d) ∧
      (19≤c → c%4=3 → base+OddSmallThree.cost c d (s-c)≤cap m s) := by
  have h : m=10 ∨ m=11 ∨ m=12 ∨ m=13 ∨ m=14 ∨ m=15 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem excluded (low : 10≤m) (high : m≤15) (K : Core G) (tri : TriangleFree G K.vertices)
    (R : Rim G K.vertices c) (lo : 5≤c) (odd : c%2=1) (hi : c≤2*m-1) : False := by
  have a:=K.lower
  have b:=K.upper
  have stock:=(facts low high a b).2.1
  have table:=rows low high ⟨K.vertices.length-(4*m+1),by omega⟩ ⟨c/2,by omega⟩
  dsimp only at table
  rw [show 4*m+1+(K.vertices.length-(4*m+1))=K.vertices.length by omega,
    show 2*(c/2)+1=c by omega] at table
  obtain ⟨short,one,three⟩:=table lo
  by_cases small : c≤15
  · have fee:=OddContactStrong.bound (cap m) K.once K.minimum K.proper tri R lo odd (by omega)
    exact Nat.not_lt_of_ge (fee.trans (short small)) K.dense
  by_cases form : c%4=1
  · have fee:=OddSmallOne.bound (cap m) K.once K.minimum K.proper tri R (by omega)
      form (by omega) (by omega)
    have due:=fee.trans (one (by omega) form)
    have dense:=K.dense
    omega
  have fee:=OddSmallThree.bound (cap m) K.once K.minimum K.proper tri R (by omega)
    (by omega) (by omega) (by omega)
  exact Nat.not_lt_of_ge (fee.trans (three (by omega) (by omega))) K.dense

theorem seed (low : 10≤m) (high : m≤15) (K : Core G) (odd :
    ¬∃ part : {v : Fin (8*m+1) // v∈K.vertices}→Bool,∀ x y : {v : Fin (8*m+1) // v∈K.vertices},
        G.Adj x.val y.val → part x≠part y) :
    ∃ k,3≤k ∧ k≤7 ∧ k%2=1 ∧ Has G K.vertices k := by
  classical
  let L:=K.vertices
  let V:={v : Fin (8*m+1) // v∈L}
  let H : SimpleGraph V:=(InitialCoreConnectivity.actualGraph G).induce {v|v∈L}
  let e:=Fintype.equivFin V
  let J:=labelled H
  have nonbip : ¬J.Bipartite := by
    rintro ⟨part,proper⟩
    apply odd
    refine ⟨fun v=>part (e v),?_⟩
    intro x y h
    apply proper (e x) (e y)
    change H.Adj (e.symm (e x)) (e.symm (e y))
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    exact h
  obtain ⟨g,⟨C⟩⟩:=(c9General% RamseyC9.Graph.shortestOddCycle_of_nonbipartite) nonbip
  let δ:=floor m L.length
  have minimum (v) : δ≤J.degreeIn (List.finRange (Fintype.card V)) v := by
    unfold J
    rw [labelled_degree]
    have same := family_degree G L K.once (e.symm v)
    have sameCard {α : Type} (left right : Fintype α) :
        @Fintype.card α left = @Fintype.card α right :=
      (@Nat.card_eq_fintype_card α left).symm.trans (@Nat.card_eq_fintype_card α right)
    exact (K.minimum _ (e.symm v).property).trans_eq (same.symm.trans (sameCard _ _))
  have size : Fintype.card V=L.length := family_order L K.once
  have degree : 10≤δ ∧ Fintype.card V≤4*δ := by
    obtain ⟨_,a,b,_⟩:=facts low high K.lower K.upper
    unfold δ L at *;omega
  have lower:=((c9General% RamseyC9.Graph.ShortestOddCycle.lengthGe) C)
  have isOdd:=((c9General% RamseyC9.Graph.ShortestOddCycle.odd) C)
  have small : g≤7 := by
    by_contra large
    have bound : (δ-2+2)*g≤2*Fintype.card V :=
      (c9General% RamseyC9.Graph.ShortestOddCycle.degree_le_twice_order) C
        (by omega) (by intro v;have h:=minimum v;omega)
    rw [show δ-2+2=δ by omega] at bound
    have many := Nat.mul_le_mul_left δ (by omega : 9≤g)
    omega
  let P:Fin g→Fin (Fintype.card V):=(c9General% RamseyC9.Graph.ShortestOddCycle.cycle) C
  have once : Function.Injective P:=(c9General% RamseyC9.Graph.ShortestOddCycle.injective) C
  exact ⟨g,by omega,small,by omega,fun i=>(e.symm (P i)).val,
    Subtype.val_injective.comp (e.symm.injective.comp once),fun i=>(e.symm (P i)).property,
    (c9General% RamseyC9.Graph.ShortestOddCycle.rim) C⟩

theorem contains (low : 10≤m) (high : m≤15) (K : Core G) (odd :
    ¬∃ part : {v : Fin (8*m+1) // v∈K.vertices}→Bool,∀ x y : {v : Fin (8*m+1) // v∈K.vertices},
        G.Adj x.val y.val → part x≠part y)
    (absent : ¬Has G K.vertices (2*m+1)) : ¬TriangleFree G K.vertices := by
  classical
  intro tri
  obtain ⟨k,lo,hi,oddK,ring⟩:=seed low high K odd
  let f (l : Nat) := l%2=1 ∧ 3≤l ∧ Has G K.vertices l
  let c:=Nat.findGreatest f (2*m-1)
  have top : c≤2*m-1 := Nat.findGreatest_le _
  have found : f c:=Nat.findGreatest_spec (P:=f) (m:=k) (by omega) ⟨oddK,lo,ring⟩
  obtain ⟨o,l,C,once,inside,edge⟩:=found
  have old : c≠3 := by
    intro eq
    have bad : Has G K.vertices 3 := eq ▸ (show Has G K.vertices c from ⟨C,once,inside,edge⟩)
    obtain ⟨D,_,h,e⟩:=bad
    exact tri _ (h 0) _ (h 1) _ (h 2) (e 0) (e 1) (e 2)
  have none : ¬Has G K.vertices (c+2) := by
    intro better
    by_cases short : c+2≤2*m-1
    · have bigger : c+2≤c:=Nat.le_findGreatest (P:=f) short ⟨by omega,by omega,better⟩
      omega
    exact absent ((show c+2=2*m+1 by omega) ▸ better)
  exact excluded low high K tri ⟨l,C,once,inside,edge,none⟩ (by omega) o (by omega)

theorem frontier (low : 10≤m) (high : m≤15) (lim : OddWideFee.Limit m) (colour : Erdos556.EdgeColouring (8*m+1)) (sym : ∀ x y,colour x y=colour y x)
    (absent : ¬MonochromaticCycle (2*m+1) colour) :
    ∃ blue,∃ K : Core (colourGraph colour sym blue),
      (¬TriangleFree (colourGraph colour sym blue) K.vertices) ∧
      ∀ D : Set {v : Fin (8*m+1) // v∈K.vertices}, D.ncard<links m →
        (((InitialCoreConnectivity.actualGraph (colourGraph colour sym blue)).induce
           {v|v∈K.vertices}).induce Dᶜ).Connected := by
  obtain ⟨blue,K,odd,network⟩:=OddWideDense.frontier low high lim colour sym absent
  refine ⟨blue,K,contains low high K odd ?_,network⟩
  rintro ⟨C,once,_,edge⟩
  exact absent ⟨C,once,blue,fun i=>(edge i).2⟩

#print axioms contains
#print axioms frontier
end Erdos556External.OddWideTriangle

namespace Erdos556External.OddWideEnd
open SimpleGraph Erdos556 RamseyC9 Erdos556.OddWindows
open GraphBicycles ActualOddBase ActualCoreComponents
open PathExtension TwoPathExtension
set_option autoImplicit false
set_option maxHeartbeats 3000000

open OddWideDense

def Extend (m : Nat) : Prop := ∀ {V : Type} [Fintype V] {δ : Nat} (G : SimpleGraph V)
    (_minimum : ∀ v,δ≤degree G.Adj v) (_lower : 4*m+1≤Fintype.card V)
    (_density : Fintype.card V+OddWideProfile.credit m≤4*δ) (_degreeFloor : m+5≤δ)
    (_volume : Fintype.card V-3<3*(δ-3+1+OddWideProfile.volume m)+OddWideProfile.volume m)
    (_connected : ∀ S : Set V,S.ncard<OddWideProfile.links m → (G.induce Sᶜ).Connected)
    (triangle : Path G.Adj 3) (_close : G.Adj (triangle.vertex 2) (triangle.vertex 0)),
    (labelled G).HasCycleLength (2*m+1)

theorem go {m : Nat} (low : 10≤m) (high : m≤15) (lim : OddWideFee.Limit m) (cycle_of_triangle : Extend m) : RamseyProperty (2*m+1) (8*m+1) := by
  classical
  intro colour sym
  by_contra absent
  obtain ⟨blue,K,triangle,network⟩:=OddWideTriangle.frontier low high lim colour sym absent
  apply triangle
  intro x hx y hy z hz xy yz zx
  let G := colourGraph colour sym blue
  let L:=K.vertices
  let V:={v : Fin (8*m+1) // v∈L}
  let H : SimpleGraph V:=(InitialCoreConnectivity.actualGraph G).induce {v|v∈L}
  let δ:=OddWideProfile.floor m L.length
  have minimum (v : V) : δ≤degree H.Adj v := by
    have same:=family_degree G L K.once v
    have sameCard {α : Type} (left right : Fintype α) :
        @Fintype.card α left = @Fintype.card α right :=
      (@Nat.card_eq_fintype_card α left).symm.trans (@Nat.card_eq_fintype_card α right)
    exact (K.minimum _ v.property).trans_eq (same.symm.trans (sameCard _ _))
  have size : Fintype.card V=L.length :=family_order L K.once
  have lower : 4*m+1≤L.length:=K.lower
  have upper : L.length≤8*m+1:=K.upper
  have valid : Fintype.card V+OddWideProfile.credit m≤4*δ ∧ m+5≤δ ∧ Fintype.card V-3<3*(δ-3+1+OddWideProfile.volume m)+OddWideProfile.volume m := by
    rw [size]
    obtain ⟨_,a,b,c⟩:=OddWideProfile.facts low high lower upper
    exact ⟨b,a,c⟩
  have connected : ∀ S : Set V,S.ncard<OddWideProfile.links m → (H.induce Sᶜ).Connected := by
    intro S small
    exact network S small
  let u : V:=⟨x,hx⟩
  let v : V:=⟨y,hy⟩
  let w : V:=⟨z,hz⟩
  have uv : H.Adj u v:=xy
  have vw : H.Adj v w:=yz
  have wu : H.Adj w u:=zx
  let R : Path H.Adj 3 := Erdos556.IndexedPaths.ofList [u,v,w]
    ⟨by simp [List.nodup_cons,uv.ne,vw.ne,wu.symm.ne],
      .cons uv (.cons vw (.single _))⟩ rfl
  obtain ⟨C,once,rim⟩:=cycle_of_triangle H minimum (by omega) valid.1 valid.2.1 valid.2.2 connected R wu
  apply absent
  let actual : Fin (2*m+1) → Fin (8*m+1) := fun i=>((Fintype.equivFin V).symm (C i)).val
  refine ⟨actual,?_,blue,fun i=>(rim i).2⟩
  intro i j same
  exact once ((Fintype.equivFin V).symm.injective (Subtype.ext same))

#print axioms go
end Erdos556External.OddWideEnd
