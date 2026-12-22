module
import all OddWideCore

namespace Erdos556External.Odd25SixProfile
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 32768

private def floors : Nat → Array Nat
  | 12 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 24, 18, 18, 19, 19, 19, 19, 20, 20, 20, 20, 21, 21, 21, 21, 22, 22, 22, 22, 23, 23, 23, 23, 24, 24, 24, 24, 25, 25, 25, 25, 26, 26, 26]
  | _ => #[]

private def caps : Nat → Array Nat
  | 12 => #[0, 0, 1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 277, 279, 282, 286, 291, 297, 304, 312, 321, 331, 342, 354, 367, 381, 396, 412, 429, 447, 466, 486, 507, 529, 552, 576, 592, 608, 624, 640, 656, 672, 688, 704, 720, 736, 752, 768, 784, 800, 817, 840, 857, 874, 892, 910, 928, 946, 965, 984, 1003, 1022, 1042, 1062, 1082, 1102, 1123, 1144, 1165, 1186, 1208, 1230, 1252, 1274, 1297, 1320, 1343, 1366, 1390, 1414, 1438, 1462, 1487, 1512, 1537]
  | _ => #[]

def cap (m s : Nat) := ((caps m)[s]?).getD 0
def floor (m s : Nat) := ((floors m)[s]?).getD 0
def links (m : Nat) := if m=10 then 9 else if m≤13 then 10 else 11
def credit (m : Nat) := if m=12 then 6 else 3
def volume (m : Nat) := if m=10 then 6 else 7
def quantity (d p : Nat) := (p+1)/2*((d-(p+2)/2)*(d-(p+2)/2))

variable {m : Nat}

theorem small (lo : 12≤m) (hi : m≤12) : ∀ s : Fin (4*m+1),
    cap m s.val=AdaptiveCutCaps.cap m 0 s.val := by
  have h : m=12 := by omega
  subst m; decide +kernel

private theorem step (lo : 12≤m) (hi : m≤12) : ∀ s : Fin (8*m+1),
    cap m s.val≤cap m (s.val+1) := by
  have h : m=12 := by omega
  subst m; decide +kernel

theorem monotone (lo : 12≤m) (hi : m≤12) {a b : Nat}
    (le : a≤b) (high : b≤8*m+1) : cap m a≤cap m b := by
  induction b with
  | zero => exact le_of_eq (congrArg (cap m) (show a=0 by omega))
  | succ b ih =>
    by_cases eq : a=b+1
    · exact le_of_eq (congrArg (cap m) eq)
    exact (ih (by omega) (by omega)).trans (step lo hi ⟨b,by omega⟩)

theorem facts (lo : 12≤m) (hi : m≤12) {s : Nat} (low : 4*m+1≤s) (high : s≤8*m+1) :
    cap m s=cap m (s-1)+(floor m s-1) ∧ m+5≤floor m s ∧ s+credit m≤4*floor m s ∧
      s-3<3*(floor m s-3+1+volume m)+volume m := by
  have rows : ∀ j : Fin (8*m+2),4*m+1≤j.val →
      cap m j.val=cap m (j.val-1)+(floor m j.val-1) ∧ m+5≤floor m j.val ∧
      j.val+credit m≤4*floor m j.val ∧
      j.val-3<3*(floor m j.val-3+1+volume m)+volume m := by
    have h : m=12 := by omega
    subst m; decide +kernel
  exact rows ⟨s,by omega⟩ low

private theorem areas (lo : 12≤m) (hi : m≤12) :
    ∀ u : Fin (4*m+1), ∀ p : Fin (2*m),
      let s:=4*m+1+u.val
      s≤8*m-8 → 3≤p.val → p.val≤2*m-3 →
      s*s/4<cap m s+1+quantity (floor m s) p.val := by
  have h : m=12 := by omega
  subst m
  decide +kernel

theorem area (lo : 12≤m) (hi : m≤12) {s p : Nat} (low : 4*m+1≤s) (high : s≤8*m-8)
    (base : 3≤p) (top : p≤2*m-3) : s*s/4<cap m s+1+quantity (floor m s) p := by
  have h:=areas lo hi ⟨s-(4*m+1),by omega⟩ ⟨p,by omega⟩
  dsimp only at h
  rw [show 4*m+1+(s-(4*m+1))=s by omega] at h
  exact h high base top

private theorem costs (lo : 12≤m) (hi : m≤12) :
    ∀ u : Fin (4*m+1), ∀ i : Fin (4*m+1),
      let s:=4*m+1+u.val
      let a:=i.val
      let t:=min (links m-1) (s-2*a)
      2*a≤s → floor m s+1≤a+t →
      min (cap m (a+t)) (cap m a+a*t)+cap m (s-a)≤cap m s := by
  have h : m=12 := by omega
  subst m
  decide +kernel

theorem cut (lo : 12≤m) (hi : m≤12) {s t a : Nat}
    (low : 4*m+1≤s) (high : s≤8*m+1) (few : t<links m)
    (less : 2*a+t≤s) (stock : floor m s+1≤a+t) :
    min (cap m (a+t)) (cap m a+a*t)+cap m (s-a)≤cap m s := by
  let v:=min (links m-1) (s-2*a)
  have larger : t≤v := by unfold v;omega
  have outer : a+v≤8*m+1 := by unfold v;omega
  have due:=costs lo hi ⟨s-(4*m+1),by omega⟩ ⟨a,by omega⟩
  dsimp only at due
  rw [show 4*m+1+(s-(4*m+1))=s by omega] at due
  have final := due (by omega) (by change floor m s+1≤a+v;omega)
  exact (Nat.add_le_add_right
    (min_le_min (monotone lo hi (Nat.add_le_add_left larger a) outer)
      (Nat.add_le_add_left (Nat.mul_le_mul_left a larger) _)) _).trans final

#print axioms small
#print axioms facts
#print axioms area
#print axioms cut
end Erdos556External.Odd25SixProfile

/-! Least-order dense subgraph of the selected colour. -/
namespace Erdos556External.Odd25SixDense
open Erdos556 RamseyC9 SimpleGraph OddWideLayer ActualSeparatorBudget
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 20000

open Odd25SixProfile (floor cap links facts)
variable {m : Nat}

theorem full (lo : 12≤m) (hi : m≤12) : cap m (8*m+1)<useful m := by
  have h : m=12 := by omega
  subst m; decide +kernel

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

theorem recruit (lo : 12≤m) (hi : m≤12) (lim : OddWideFee.Limit m) (colour : Erdos556.EdgeColouring (8*m+1)) (sym : ∀ x y,colour x y=colour y x)
    (absent : ¬MonochromaticCycle (2*m+1) colour) :
    ∃ blue,Nonempty (Data colour sym blue) ∧ Nonempty (Core (colourGraph colour sym blue)) := by
  classical
  obtain ⟨c,dense,T,big,two,nonbip⟩:=OddWideFront.select (by omega) (by omega) lim colour sym absent
  let H:=colourGraph colour sym c
  let D : Data colour sym c := {
    absent:=absent
    stable:=OddWideFront.stable (by omega) colour sym c absent
    lo:=by omega
    hi:=by omega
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
      Odd25SixProfile.small lo hi ⟨L.length,by omega⟩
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

theorem nonbip (lo : 12≤m) (hi : m≤12) (D : Data colour sym blue) (K : Core (colourGraph colour sym blue))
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
  have profile:=facts lo hi low high
  have density : cap m s+1≤(colourGraph colour sym blue).edgeCountIn K.vertices := K.dense
  have minimumCredit : 3≤Odd25SixProfile.credit m := by unfold Odd25SixProfile.credit;split_ifs <;>omega
  refine OddWideBip.excluded D K.once part proper (floor m s) profile.2.1 K.lower
    ((Nat.add_le_add_left minimumCredit s).trans profile.2.2.1) K.minimum ?_
  intro p base top
  exact (Odd25SixProfile.area lo hi low small base top).trans_le (Nat.add_le_add_right density _)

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

theorem connectivity (lo : 12≤m) (hi : m≤12) (K : Core G) :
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
  · have due:=Odd25SixProfile.cut lo hi low high few (a:=A.length) (by omega) left
    rw [show K.vertices.length-A.length=S.length+B.length by omega] at due
    rw [Nat.add_comm S.length B.length] at rightCap
    rw [Nat.add_comm S.length B.length] at due
    omega
  have due:=Odd25SixProfile.cut lo hi low high few (a:=B.length) (by omega) right
  rw [show K.vertices.length-B.length=A.length+S.length by omega] at due
  omega

theorem frontier (lo : 12≤m) (hi : m≤12) (lim : OddWideFee.Limit m) (colour : Erdos556.EdgeColouring (8*m+1)) (sym : ∀ x y,colour x y=colour y x)
    (absent : ¬MonochromaticCycle (2*m+1) colour) :
    ∃ blue,∃ K : Core (colourGraph colour sym blue),
      (¬∃ part : {v : Fin (8*m+1) // v∈K.vertices}→Bool,∀ x y : {v : Fin (8*m+1) // v∈K.vertices},
        (colourGraph colour sym blue).Adj x.val y.val → part x≠part y) ∧
      ∀ D : Set {v : Fin (8*m+1) // v∈K.vertices}, D.ncard<links m →
        (((InitialCoreConnectivity.actualGraph (colourGraph colour sym blue)).induce
           {v|v∈K.vertices}).induce Dᶜ).Connected := by
  obtain ⟨blue,⟨D⟩,⟨K⟩⟩:=recruit lo hi lim colour sym absent
  exact ⟨blue,K,fun ⟨part,proper⟩=>nonbip lo hi D K part proper,connectivity lo hi K⟩

#print axioms frontier
end Erdos556External.Odd25SixDense

namespace Erdos556External.Odd25SixTriangle
open Erdos556 RamseyC9 Odd25SixDense OddContactPath
open ActualOddBase ActualCoreComponents
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 32768

open Odd25SixProfile (cap floor links facts)
variable {m : Nat} {G : Graph (8*m+1)} {c : Nat}

private theorem rows (lo : 12≤m) (hi : m≤12) :
    ∀ u : Fin (4*m+1), ∀ v : Fin m,
      let s:=4*m+1+u.val
      let c:=2*v.val+1
      let d:=floor m s
      let base:=cap m (s-c)+((c-1)*(c-1)/4+1)
      5≤c →
      (c≤15 → base+OddContactBound.cost c d (s-c)≤cap m s) ∧
      (17≤c → c%4=1 → base+(c/4)*(s-c)≤cap m s+OddSmallOne.gain c d) ∧
      (19≤c → c%4=3 → base+OddSmallThree.cost c d (s-c)≤cap m s) := by
  have h : m=12 := by omega
  subst m; decide +kernel

theorem excluded (low : 12≤m) (high : m≤12) (K : Core G) (tri : TriangleFree G K.vertices)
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

theorem seed (low : 12≤m) (high : m≤12) (K : Core G) (odd :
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

theorem contains (low : 12≤m) (high : m≤12) (K : Core G) (odd :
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

theorem frontier (low : 12≤m) (high : m≤12) (lim : OddWideFee.Limit m) (colour : Erdos556.EdgeColouring (8*m+1)) (sym : ∀ x y,colour x y=colour y x)
    (absent : ¬MonochromaticCycle (2*m+1) colour) :
    ∃ blue,∃ K : Core (colourGraph colour sym blue),
      (¬TriangleFree (colourGraph colour sym blue) K.vertices) ∧
      ∀ D : Set {v : Fin (8*m+1) // v∈K.vertices}, D.ncard<links m →
        (((InitialCoreConnectivity.actualGraph (colourGraph colour sym blue)).induce
           {v|v∈K.vertices}).induce Dᶜ).Connected := by
  obtain ⟨blue,K,odd,network⟩:=Odd25SixDense.frontier low high lim colour sym absent
  refine ⟨blue,K,contains low high K odd ?_,network⟩
  rintro ⟨C,once,_,edge⟩
  exact absent ⟨C,once,blue,fun i=>(edge i).2⟩

#print axioms contains
#print axioms frontier
end Erdos556External.Odd25SixTriangle

namespace Erdos556External.Odd25SixEnd
open SimpleGraph Erdos556 RamseyC9 Erdos556.OddWindows
open GraphBicycles ActualOddBase ActualCoreComponents
open PathExtension TwoPathExtension
set_option autoImplicit false
set_option maxHeartbeats 3000000

open Odd25SixDense

def Extend (m : Nat) : Prop := ∀ {V : Type} [Fintype V] {δ : Nat} (G : SimpleGraph V)
    (_minimum : ∀ v,δ≤degree G.Adj v) (_lower : 4*m+1≤Fintype.card V)
    (_density : Fintype.card V+Odd25SixProfile.credit m≤4*δ) (_degreeFloor : m+5≤δ)
    (_volume : Fintype.card V-3<3*(δ-3+1+Odd25SixProfile.volume m)+Odd25SixProfile.volume m)
    (_connected : ∀ S : Set V,S.ncard<Odd25SixProfile.links m → (G.induce Sᶜ).Connected)
    (triangle : Path G.Adj 3) (_close : G.Adj (triangle.vertex 2) (triangle.vertex 0)),
    (labelled G).HasCycleLength (2*m+1)

theorem go {m : Nat} (low : 12≤m) (high : m≤12) (lim : OddWideFee.Limit m) (cycle_of_triangle : Extend m) : RamseyProperty (2*m+1) (8*m+1) := by
  classical
  intro colour sym
  by_contra absent
  obtain ⟨blue,K,triangle,network⟩:=Odd25SixTriangle.frontier low high lim colour sym absent
  apply triangle
  intro x hx y hy z hz xy yz zx
  let G := colourGraph colour sym blue
  let L:=K.vertices
  let V:={v : Fin (8*m+1) // v∈L}
  let H : SimpleGraph V:=(InitialCoreConnectivity.actualGraph G).induce {v|v∈L}
  let δ:=Odd25SixProfile.floor m L.length
  have minimum (v : V) : δ≤degree H.Adj v := by
    have same:=family_degree G L K.once v
    have sameCard {α : Type} (left right : Fintype α) :
        @Fintype.card α left = @Fintype.card α right :=
      (@Nat.card_eq_fintype_card α left).symm.trans (@Nat.card_eq_fintype_card α right)
    exact (K.minimum _ v.property).trans_eq (same.symm.trans (sameCard _ _))
  have size : Fintype.card V=L.length :=family_order L K.once
  have lower : 4*m+1≤L.length:=K.lower
  have upper : L.length≤8*m+1:=K.upper
  have valid : Fintype.card V+Odd25SixProfile.credit m≤4*δ ∧ m+5≤δ ∧ Fintype.card V-3<3*(δ-3+1+Odd25SixProfile.volume m)+Odd25SixProfile.volume m := by
    rw [size]
    obtain ⟨_,a,b,c⟩:=Odd25SixProfile.facts low high lower upper
    exact ⟨b,a,c⟩
  have connected : ∀ S : Set V,S.ncard<Odd25SixProfile.links m → (H.induce Sᶜ).Connected := by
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
end Erdos556External.Odd25SixEnd
