module
public meta import Lean.PrivateName
import all Erdos556External.InitialCoreConnectivity
import all C51RankedJoinPath
import all C51SixCutContacts
import all C51ActualCutShores
import all C47CutBridgeAssembly
import all C47DenseShortPath
import all Erdos556External.Even47GraphCaps
import all EvenSeparatorDeficit
import all C47CutPortals
import all C43CutPortals
import all C47ThinShoreClosure
import all C41CutPortals
import all Erdos556External.DiracActualCycle
import all Erdos556External.HamiltonConnectedClosure
import all C46ClosureNumbers
import all C46TruncatedShore
import all Erdos556External.CutEdgeBudget
import all C51HamiltonPaidDispatch

-- C35RankedProfileData
section
/-! Numeric data of the final candidate C43 ramp. -/
namespace Erdos556External.C35RankedProfileData

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def caps : Array Nat := #[0, 0, 1, 3, 6, 10, 15, 21, 28, 36, 45, 55,
  66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253,
  276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 562,
  564, 567, 571, 576, 582, 589, 597, 606, 616, 627, 639, 652,
  666, 681, 697, 714, 732, 751, 771, 792, 814, 837, 861, 886,
  912, 939, 967, 996, 1026, 1057, 1089, 1122, 1123, 1148, 1173, 1198,
  1223, 1248, 1272, 1296, 1320, 1344, 1368, 1392, 1419, 1444, 1468, 1492,
  1516, 1542, 1566, 1591, 1616, 1641, 1666, 1691, 1717, 1743, 1769, 1795,
  1822, 1849, 1876, 1903, 1931, 1959, 1987, 2015, 2043, 2072, 2101, 2130,
  2159, 2188, 2218, 2248, 2278, 2308, 2338, 2369, 2400, 2431, 2462, 2493,
  2525, 2557, 2589, 2621, 2653, 2686, 2719, 2752, 2785, 2819, 2853, 2887,
  2921, 2956, 2991, 3026, 3061, 3097]
private def degrees : Array Nat := #[26, 26, 26, 26, 26, 25, 25, 25, 25, 25, 25, 28,
  26, 25, 25, 25, 27, 25, 26, 26, 26, 26, 26, 27,
  27, 27, 27, 28, 28, 28, 28, 29, 29, 29, 29, 29,
  30, 30, 30, 30, 30, 31, 31, 31, 31, 31, 32, 32,
  32, 32, 32, 33, 33, 33, 33, 33, 34, 34, 34, 34,
  35, 35, 35, 35, 36, 36, 36, 36, 37]
private def linksData : Array Nat := #[15, 16, 16, 16, 17, 18, 18, 18, 18, 18, 18, 16,
  18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 18,
  18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 21,
  18, 18, 18, 21, 22, 18, 18, 21, 22, 23, 18, 21,
  22, 23, 24, 21, 22, 23, 24, 25, 22, 23, 24, 25,
  22, 23, 24, 25, 22, 23, 24, 25, 22]
private def plainData : Array Nat := #[5, 7, 8, 9, 10, 10, 11, 11, 11, 11, 11, 11,
  11, 11, 11, 11, 11, 11, 11, 10, 10, 10, 11, 11,
  11, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12,
  12, 12, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14,
  14, 14, 15, 15, 15, 15, 15, 15, 16, 16, 17, 17,
  18, 18, 18, 18, 19, 19, 19, 20, 21]

def ceiling (s : Nat) : Nat := caps[s]?.getD 0
def degree (s : Nat) : Nat := degrees[s-69]?.getD 0
def links (s : Nat) : Nat := linksData[s-69]?.getD 0
def plainThrough (s : Nat) : Nat := plainData[s-69]?.getD 0

theorem terminal : ceiling 137=3097 := by decide +kernel

private theorem monotoneStep (s : Fin 137) : ceiling s.val≤ceiling (s.val+1) := by
  have full : ∀ i : Fin 137, ceiling i.val≤ceiling (i.val+1) := by decide +kernel
  exact full s

theorem monotone {a b : Nat} (ordered : a≤b) (top : b≤137) : ceiling a≤ceiling b := by
  induction b with
  | zero => rw [show a=0 by omega]
  | succ b ih =>
    by_cases last : a=b+1
    · rw [last]
    exact (ih (by omega) (by omega)).trans (monotoneStep ⟨b,by omega⟩)

theorem rowSizes {s : Nat} (late : 69≤s) (top : s≤137) :
    links s≤s ∧ plainThrough s<links s ∧ links s≤degree s+1 := by
  have full : ∀ i : Fin 138,69 ≤ i.val →
      links i.val ≤ i.val ∧ plainThrough i.val<links i.val ∧ links i.val ≤ degree i.val+1 := by
    decide +kernel
  exact full ⟨s,by omega⟩ late

#print axioms terminal
#print axioms monotone
#print axioms rowSizes
end Erdos556External.C35RankedProfileData
end

-- C35AdaptiveCut
section
/-! A whole cut can be paid by joining a short component path to a ranked
Hamiltonian path in the other shore. -/
namespace Erdos556External.C35AdaptiveCut

open Erdos556 SimpleGraph RamseyC9 Finset SeparatorGeometry EvenSeparatorInsertion Even47Numerics
open scoped Classical BigOperators
universe u
set_option autoImplicit false

def reach (k : Nat) : Nat := 3*(k-1)-1

structure Ready (a t b d h lower k : Nat) : Prop where
  few : 4<t
  leftSize : 3≤a
  rightWide : b<6*(d-t)
  degree : 2≤d-t
  lowerMode : lower=1 ∨ (lower=2 ∧ h+2≤a ∧ k=6)
  more : 4≤k
  shortRight : b<k*((d-t)+1)
  pathRoom : a+reach k≤32
  cutRoom : 32-a-lower+2≤t
  hamilton : ∀ z,d-t≤z → 2*z≤a → 2*h<(a-1-z)*z
  ranks : ∀ j,j<32-a-lower → 2*(h/(t-2-(32-a-lower)+j+1))+j<a-1

theorem cycle {V : Type u} [Fintype V] {n d h lower k : Nat}
    (G : SimpleGraph V) (ambient : Graph n) (embed : V ↪ Fin n)
    (relation : ∀ x y,G.Adj x y ↔ ambient.Adj (embed x) (embed y))
    (D : Set V) (minimal : ∀ U : Set V,U.ncard<D.ncard → (G.induce Uᶜ).Connected)
    (A S R : List V) (once : (A++S++R).Nodup) (cover : ∀ x : V,x∈A++S++R)
    (removed : ∀ x : V,x∈S ↔ x∈D) (nonemptyA : A≠[]) (nonemptyR : R≠[])
    (split : ∀ x∈A,∀ y∈R,¬G.Adj x y)
    (globalDegree : ∀ x,d≤TwoPathExtension.degree G.Adj x)
    (degreeRows : ∀ x∈A.map embed,
      d≤ambient.degreeIn ((A.map embed)++(S.map embed)++(R.map embed)) x)
    (fewDefects : EvenSeparatorDeficit.deficit ambient (A.map embed) (S.map embed)≤h)
    (ready : Ready A.length S.length R.length d h lower k) :
    ExteriorBlockReduction.ContainsExact ambient 35 := by
  classical
  obtain ⟨sides⟩ := C51ActualCutShores.locate G D A S R once cover removed nonemptyA nonemptyR split
  let B := sides.right
  let C := sides.left
  obtain ⟨ndAS,ndR,shores⟩ := List.nodup_append.mp once
  obtain ⟨ndA,ndS,cutApart⟩ := List.nodup_append.mp ndAS
  have dCard : D.ncard=S.length := by
    have identifies : D=(S.toFinset : Set V) := by ext x; simpa using (removed x).symm
    rw [identifies,Set.ncard_coe_finset,List.toFinset_card_of_nodup ndS]
  let L := (A.map embed).toFinset
  let T := (S.map embed).toFinset
  have lSize : L.card=A.length := by
    change ((A.map embed).toFinset).card=A.length
    rw [List.toFinset_card_of_nodup (ndA.map embed.injective),List.length_map]
  have tSize : T.card=S.length := by
    change ((S.map embed).toFinset).card=S.length
    rw [List.toFinset_card_of_nodup (ndS.map embed.injective),List.length_map]
  have ambientApart : Disjoint L T := by
    apply Finset.disjoint_left.mpr
    intro x xl xt
    obtain ⟨a,ha,ea⟩ := List.mem_map.mp (List.mem_toFinset.mp xl)
    obtain ⟨s,hs,es⟩ := List.mem_map.mp (List.mem_toFinset.mp xt)
    exact cutApart a ha s hs (embed.injective (ea.trans es.symm))
  have rOutside (z : B) : embed z.val.val∉L := by
    intro inside
    obtain ⟨a,ha,ea⟩ := List.mem_map.mp (List.mem_toFinset.mp inside)
    exact shores a (List.mem_append_left S ha) z.val.val (sides.rightOn z) (embed.injective ea)
  have mapLeft (z : C) : embed z.val.val∈L :=
    List.mem_toFinset.mpr (List.mem_map_of_mem (sides.leftOn z))
  have mapCut (z : D) : embed z.val∈T :=
    List.mem_toFinset.mpr (List.mem_map_of_mem ((removed z.val).2 z.property))
  have compare : L.toList.Perm (A.map embed) := by
    apply (List.perm_ext_iff_of_nodup L.nodup_toList (ndA.map embed.injective)).mpr
    intro x
    simp [L]
  have cross (x : Fin n) (hx : x∈A.map embed) (y : Fin n) (hy : y∈R.map embed) : ¬ambient.Adj x y := by
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
    exact fun e => split u hu v hv ((relation u v).2 e)
  let δ := d-S.length
  have minLeft (x : Fin n) (hx : x∈L) : δ≤ambient.degreeIn L.toList x := by
    have inA : x∈A.map embed := List.mem_toFinset.mp hx
    have low := degreeRows x inA
    have empty := CutEdgeBudget.degree_zero ambient (R.map embed) x (cross x inA)
    rw [ambient.degreeIn_append,ambient.degreeIn_append,empty,Nat.add_zero] at low
    have upper : ambient.degreeIn (S.map embed) x≤(S.map embed).length := List.countP_le_length
    have count : ambient.degreeIn L.toList x=ambient.degreeIn (A.map embed) x := compare.countP_eq _
    rw [count]
    simp only [List.length_map] at upper
    dsimp [δ]
    omega
  have minimumComponent (F : (G.induce Dᶜ).ConnectedComponent) (x : F) :
      δ≤@TwoPathExtension.degree F (Fintype.ofFinite F) F.toSimpleGraph.Adj x := by
    have high := component_degree_bound G D F x
    have low := globalDegree x.val.val
    dsimp [δ]
    omega
  have stock (F : (G.induce Dᶜ).ConnectedComponent) : 2≤Nat.card F := by
    obtain ⟨x⟩ := F.connected_toSimpleGraph.nonempty
    have high := degree_below_order F.toSimpleGraph x
    have low := minimumComponent F x
    have enough : 2≤δ := ready.degree
    omega
  have manyB := C51ActualCutShores.rightOrder sides ndR
  have smallB : Nat.card B<6*δ := manyB.trans_lt ready.rightWide
  have shortB : Nat.card B<k*(δ+1) := manyB.trans_lt ready.shortRight
  have fewD : 4<D.ncard := by rw [dCard]; exact ready.few
  have smallMissing : (EdgeDeficitBudget.missing ambient).edgeCountIn L.toList≤h := by
    have counted := (EdgeDeficitBudget.missing ambient).edgeCountIn_perm compare
    unfold EvenSeparatorDeficit.deficit at fewDefects
    omega
  have smallCross : (∑ x∈T,(missed ambient L x).card)≤h := by
    unfold EvenSeparatorDeficit.deficit at fewDefects
    exact (Nat.le_add_left _ _).trans fewDefects
  have portal :
      ∃ (s t : D) (x y : B),s≠t ∧ Contact B s x ∧ Contact B t y ∧
      (∃ a∈L,∃ b∈L,a≠b ∧ ambient.Adj (embed t.val) a ∧ ambient.Adj (embed s.val) b) ∧
      ∃ q : Nat,lower≤q ∧ q≤reach k ∧ Nonempty (ComponentPath B.toSimpleGraph q x y) := by
    rcases ready.lowerMode with rfl | ⟨rfl,spare,rfl⟩
    · obtain ⟨s,t,a,b,x,y,different,ab,sa,tb,sx,ty,walk⟩ := C51SixCutContacts.paired
        G D B C sides.different minimal fewD smallB (stock B) (stock C) (minimumComponent B)
      have neq : embed b.val.val≠embed a.val.val :=
        fun equal => ab (Subtype.ext (Subtype.ext (embed.injective equal.symm)))
      obtain ⟨p,hp,_,⟨walk⟩⟩ := walk
      have diff : x≠y := by
        intro same
        have equal := walk.path.injective (walk.starts.trans (same.trans walk.ends.symm))
        have indices := congrArg (fun i : Fin (p+1)=>i.val) equal
        change 0=p at indices
        omega
      let : Fintype B := Fintype.ofFinite B
      rw [Nat.card_eq_fintype_card] at shortB
      obtain ⟨p,hi,P,starts,ends⟩ := C47DenseShortPath.between (k:=k) B.toSimpleGraph
        (minimumComponent B) shortB B.connected_toSimpleGraph x y
      have low : 1≤p := by
        by_contra! small
        have zero : p=0 := by omega
        subst p
        exact diff (starts.symm.trans ends)
      exact ⟨s,t,x,y,different,sx,ty,⟨embed b.val.val,mapLeft b,embed a.val.val,mapLeft a,neq,
        (relation t.val b.val.val).1 tb,(relation s.val a.val.val).1 sa⟩,p,low,
        (by unfold reach;omega),⟨⟨P,starts,ends⟩⟩⟩
    · obtain ⟨s,t,x,y,different,sx,ty,walk⟩ := C51SixCutContacts.route
        G D B C sides.different minimal fewD ready.degree smallB (minimumComponent B)
      have enough : h+2≤L.card := by rwa [lSize]
      have links := C51RankedJoinPath.contacts ambient L T (embed t.val) (embed s.val)
        (mapCut t) (mapCut s) enough smallCross
      exact ⟨s,t,x,y,different,sx,ty,links,walk⟩
  obtain ⟨s,t,x,y,st,sx,ty,links,q,low,high,⟨back⟩⟩ := portal
  let r := 32-A.length-q
  have rLeast : r≤32-A.length-lower := by dsimp [r];omega
  have enoughA : 3≤L.card := by rw [lSize];exact ready.leftSize
  have enoughT : r+2≤T.card := by rw [tSize];exact (Nat.add_le_add_right rLeast 2).trans ready.cutRoom
  have hamilton (z : Nat) (lo : δ≤z) (hi : 2*z≤L.card) :
      2*(EdgeDeficitBudget.missing ambient).edgeCountIn L.toList<(L.card-1-z)*z := by
    rw [lSize] at hi ⊢
    exact (Nat.mul_le_mul_left 2 smallMissing).trans_lt (ready.hamilton z lo hi)
  have room (i : Nat) (hi : i<r) : 2*(h/(T.card-2-r+i+1))+i<L.card-1 := by
    rw [lSize,tSize]
    have budget := ready.ranks i (hi.trans_le rLeast)
    have smaller : S.length-2-(32-A.length-lower)+i+1≤S.length-2-r+i+1 := by omega
    have amount := Nat.div_le_div_left (a:=h) smaller (by omega)
    omega
  have neq : embed t.val≠embed s.val := fun eq => st (Subtype.ext (embed.injective eq.symm))
  obtain ⟨lead⟩ := C51RankedJoinPath.between ambient L T (embed t.val) (embed s.val)
    enoughA ambientApart (mapCut t) (mapCut s) neq enoughT
    (show 1≤δ from (by decide : 1≤2).trans ready.degree) minLeft hamilton smallCross room links
  have apart (z : B) : embed z.val.val∉L∪T := by
    intro inside
    rcases mem_union.mp inside with inL | inT
    · exact rOutside z inL
    obtain ⟨a,ha,equal⟩ := List.mem_map.mp (List.mem_toFinset.mp inT)
    exact z.val.property ((embed.injective equal) ▸ (removed a).1 ha)
  have length : L.card+r+1+(q+2)=35 := by
    have maxA := ready.pathRoom
    rw [lSize]
    dsimp [r]
    omega
  rw [←length]
  exact C47CutBridgeAssembly.closes G ambient embed (fun x y => (relation x y).1) D B (L∪T)
    s t st x y sx ty back lead apart (by omega)

theorem bound {V : Type u} [Fintype V] {n s d h lower k : Nat} {f : Nat → Nat}
    (G : SimpleGraph V) (ambient : Graph n) (embed : V ↪ Fin n)
    (relation : ∀ x y,G.Adj x y ↔ ambient.Adj (embed x) (embed y))
    (D : Set V) (minimal : ∀ U : Set V,U.ncard<D.ncard → (G.induce Uᶜ).Connected)
    (A S R : List V) (once : (A++S++R).Nodup) (cover : ∀ x : V,x∈A++S++R)
    (removed : ∀ x : V,x∈S ↔ x∈D) (someA : A≠[]) (someR : R≠[])
    (split : ∀ x∈A,∀ y∈R,¬G.Adj x y)
    (minCore : ∀ x,d≤TwoPathExtension.degree G.Adj x)
    (minRows : ∀ x∈A.map embed,d≤ambient.degreeIn ((A.map embed)++(S.map embed)++(R.map embed)) x)
    (right : ambient.edgeCountIn ((S.map embed)++(R.map embed))≤f (S.length+R.length))
    (avoid : ¬ExteriorBlockReduction.ContainsExact ambient 35)
    (cost : f (S.length+R.length)+pairs (A.length+S.length)-pairs S.length-(h+1)≤f s)
    (ready : Ready A.length S.length R.length d h lower k) :
    ambient.edgeCountIn ((A.map embed)++(S.map embed)++(R.map embed))≤f s := by
  have charged : h<EvenSeparatorDeficit.deficit ambient (A.map embed) (S.map embed) := by
    by_contra! allowed
    exact avoid (cycle G ambient embed relation D minimal A S R once cover
      removed someA someR split minCore minRows allowed ready)
  have onceMapped : (A.map embed++S.map embed++R.map embed).Nodup := by
    simpa only [List.map_append] using once.map embed.injective
  have cross (x : Fin n) (hx : x∈A.map embed) (y : Fin n) (hy : y∈R.map embed) : ¬ambient.Adj x y := by
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
    exact fun e => split u hu v hv ((relation u v).2 e)
  have paid := EvenSeparatorDeficit.bound ambient _ _ _ onceMapped cross right charged
  exact paid.trans (by simpa only [List.length_append,List.length_map] using cost)

#print axioms cycle
#print axioms bound
end Erdos556External.C35AdaptiveCut
end

-- C35FarCut
section
/-! A whole cut can be paid by joining a short component path to a ranked
Hamiltonian path in the other shore. -/
namespace Erdos556External.C35FarCut

open Erdos556 SimpleGraph RamseyC9 Finset SeparatorGeometry EvenSeparatorInsertion Even47Numerics
open scoped Classical BigOperators
universe u
set_option autoImplicit false

def reach (k : Nat) : Nat := 3*(k-1)-1

structure Ready (a t b d h lower k : Nat) : Prop where
  leftSize : 3≤a
  modes : k=5 ∨ k=6
  rightWide : b<k*((d-t)+1)
  degree : 2≤d-t
  lowerMode : (lower=2 ∧ 4+h/(a-1)<t) ∨
    (lower=3 ∧ 12+h/(a-1)<t ∧ 6≤d-t ∧ b<6*(d-t))
  pathRoom : a+reach k≤32
  cutRoom : 32-a-lower+2≤t
  hamilton : ∀ z,d-t≤z → 2*z≤a → 2*h<(a-1-z)*z
  ranks : ∀ j,j<32-a-lower → 2*(h/(t-2-(32-a-lower)+j+1))+j<a-1

theorem cycle {V : Type u} [Fintype V] {n d h lower k : Nat}
    (G : SimpleGraph V) (ambient : Graph n) (embed : V ↪ Fin n)
    (relation : ∀ x y,G.Adj x y ↔ ambient.Adj (embed x) (embed y))
    (D : Set V) (minimal : ∀ U : Set V,U.ncard<D.ncard → (G.induce Uᶜ).Connected)
    (A S R : List V) (once : (A++S++R).Nodup) (cover : ∀ x : V,x∈A++S++R)
    (removed : ∀ x : V,x∈S ↔ x∈D) (nonemptyA : A≠[]) (nonemptyR : R≠[])
    (split : ∀ x∈A,∀ y∈R,¬G.Adj x y)
    (globalDegree : ∀ x,d≤TwoPathExtension.degree G.Adj x)
    (degreeRows : ∀ x∈A.map embed,
      d≤ambient.degreeIn ((A.map embed)++(S.map embed)++(R.map embed)) x)
    (fewDefects : EvenSeparatorDeficit.deficit ambient (A.map embed) (S.map embed)≤h)
    (ready : Ready A.length S.length R.length d h lower k) :
    ExteriorBlockReduction.ContainsExact ambient 35 := by
  classical
  obtain ⟨sides⟩ := C51ActualCutShores.locate G D A S R once cover removed nonemptyA nonemptyR split
  let B := sides.right
  let C := sides.left
  obtain ⟨ndAS,ndR,shores⟩ := List.nodup_append.mp once
  obtain ⟨ndA,ndS,cutApart⟩ := List.nodup_append.mp ndAS
  have dCard : D.ncard=S.length := by
    have identifies : D=(S.toFinset : Set V) := by ext x; simpa using (removed x).symm
    rw [identifies,Set.ncard_coe_finset,List.toFinset_card_of_nodup ndS]
  let L := (A.map embed).toFinset
  let T := (S.map embed).toFinset
  have lSize : L.card=A.length := by
    change ((A.map embed).toFinset).card=A.length
    rw [List.toFinset_card_of_nodup (ndA.map embed.injective),List.length_map]
  have tSize : T.card=S.length := by
    change ((S.map embed).toFinset).card=S.length
    rw [List.toFinset_card_of_nodup (ndS.map embed.injective),List.length_map]
  have ambientApart : Disjoint L T := by
    apply Finset.disjoint_left.mpr
    intro x xl xt
    obtain ⟨a,ha,ea⟩ := List.mem_map.mp (List.mem_toFinset.mp xl)
    obtain ⟨s,hs,es⟩ := List.mem_map.mp (List.mem_toFinset.mp xt)
    exact cutApart a ha s hs (embed.injective (ea.trans es.symm))
  have rOutside (z : B) : embed z.val.val∉L := by
    intro inside
    obtain ⟨a,ha,ea⟩ := List.mem_map.mp (List.mem_toFinset.mp inside)
    exact shores a (List.mem_append_left S ha) z.val.val (sides.rightOn z) (embed.injective ea)
  have mapLeft (z : C) : embed z.val.val∈L :=
    List.mem_toFinset.mpr (List.mem_map_of_mem (sides.leftOn z))
  have mapCut (z : D) : embed z.val∈T :=
    List.mem_toFinset.mpr (List.mem_map_of_mem ((removed z.val).2 z.property))
  have compare : L.toList.Perm (A.map embed) := by
    apply (List.perm_ext_iff_of_nodup L.nodup_toList (ndA.map embed.injective)).mpr
    intro x
    simp [L]
  have cross (x : Fin n) (hx : x∈A.map embed) (y : Fin n) (hy : y∈R.map embed) : ¬ambient.Adj x y := by
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
    exact fun e => split u hu v hv ((relation u v).2 e)
  let δ := d-S.length
  have minLeft (x : Fin n) (hx : x∈L) : δ≤ambient.degreeIn L.toList x := by
    have inA : x∈A.map embed := List.mem_toFinset.mp hx
    have low := degreeRows x inA
    have empty := CutEdgeBudget.degree_zero ambient (R.map embed) x (cross x inA)
    rw [ambient.degreeIn_append,ambient.degreeIn_append,empty,Nat.add_zero] at low
    have upper : ambient.degreeIn (S.map embed) x≤(S.map embed).length := List.countP_le_length
    have count : ambient.degreeIn L.toList x=ambient.degreeIn (A.map embed) x := compare.countP_eq _
    rw [count]
    simp only [List.length_map] at upper
    dsimp [δ]
    omega
  have minimumComponent (F : (G.induce Dᶜ).ConnectedComponent) (x : F) :
      δ≤@TwoPathExtension.degree F (Fintype.ofFinite F) F.toSimpleGraph.Adj x := by
    have high := component_degree_bound G D F x
    have low := globalDegree x.val.val
    dsimp [δ]
    omega
  have manyB := C51ActualCutShores.rightOrder sides ndR
  have smallB : Nat.card B<k*(δ+1) := manyB.trans_lt ready.rightWide
  have smallMissing : (EdgeDeficitBudget.missing ambient).edgeCountIn L.toList≤h := by
    have counted := (EdgeDeficitBudget.missing ambient).edgeCountIn_perm compare
    unfold EvenSeparatorDeficit.deficit at fewDefects
    omega
  have smallCross : (∑ x∈T,(missed ambient L x).card)≤h := by
    unfold EvenSeparatorDeficit.deficit at fewDefects
    exact (Nat.le_add_left _ _).trans fewDefects
  let φ : D ↪ Fin n := ⟨fun s=>embed s.val,embed.injective.comp Subtype.val_injective⟩
  have mode : (lower=2 ∧ 4+h/(L.card-1)<D.ncard) ∨
      (lower=3 ∧ 12+h/(L.card-1)<D.ncard ∧ 6≤δ ∧ Nat.card B<6*δ) := by
    rw [lSize,dCard]
    rcases ready.lowerMode with first | ⟨last,space,degree,wide⟩
    · exact Or.inl first
    exact Or.inr ⟨last,space,degree,manyB.trans_lt wide⟩
  have twoA : 2≤L.card := by rw [lSize]; have low := ready.leftSize; omega
  have portal : C47CutPortals.Portal B ambient L φ lower (reach k) := by
    rcases ready.modes with rfl | rfl
    · exact C47CutPortals.far G D B C sides.different minimal ambient L T φ
        mapCut twoA ready.degree smallCross smallB (minimumComponent B) mode
    exact C43CutPortals.far G D B C sides.different minimal ambient L T φ
      mapCut twoA ready.degree smallCross smallB (minimumComponent B) mode
  obtain ⟨s,t,x,y,st,sx,ty,links,q,low,high,⟨back⟩⟩ := portal
  let r := 32-A.length-q
  have rLeast : r≤32-A.length-lower := by dsimp [r];omega
  have enoughA : 3≤L.card := by rw [lSize];exact ready.leftSize
  have enoughT : r+2≤T.card := by rw [tSize];exact (Nat.add_le_add_right rLeast 2).trans ready.cutRoom
  have hamilton (z : Nat) (lo : δ≤z) (hi : 2*z≤L.card) :
      2*(EdgeDeficitBudget.missing ambient).edgeCountIn L.toList<(L.card-1-z)*z := by
    rw [lSize] at hi ⊢
    exact (Nat.mul_le_mul_left 2 smallMissing).trans_lt (ready.hamilton z lo hi)
  have room (i : Nat) (hi : i<r) : 2*(h/(T.card-2-r+i+1))+i<L.card-1 := by
    rw [lSize,tSize]
    have budget := ready.ranks i (hi.trans_le rLeast)
    have smaller : S.length-2-(32-A.length-lower)+i+1≤S.length-2-r+i+1 := by omega
    have amount := Nat.div_le_div_left (a:=h) smaller (by omega)
    omega
  have neq : embed t.val≠embed s.val := fun eq => st (Subtype.ext (embed.injective eq.symm))
  obtain ⟨lead⟩ := C51RankedJoinPath.between ambient L T (embed t.val) (embed s.val)
    enoughA ambientApart (mapCut t) (mapCut s) neq enoughT
    (show 1≤δ from (by decide : 1≤2).trans ready.degree) minLeft hamilton smallCross room links
  have apart (z : B) : embed z.val.val∉L∪T := by
    intro inside
    rcases mem_union.mp inside with inL | inT
    · exact rOutside z inL
    obtain ⟨a,ha,equal⟩ := List.mem_map.mp (List.mem_toFinset.mp inT)
    exact z.val.property ((embed.injective equal) ▸ (removed a).1 ha)
  have length : L.card+r+1+(q+2)=35 := by
    have maxA := ready.pathRoom
    rw [lSize]
    dsimp [r]
    omega
  rw [←length]
  exact C47CutBridgeAssembly.closes G ambient embed (fun x y => (relation x y).1) D B (L∪T)
    s t st x y sx ty back lead apart (by omega)

theorem bound {V : Type u} [Fintype V] {n s d h lower k : Nat} {f : Nat → Nat}
    (G : SimpleGraph V) (ambient : Graph n) (embed : V ↪ Fin n)
    (relation : ∀ x y,G.Adj x y ↔ ambient.Adj (embed x) (embed y))
    (D : Set V) (minimal : ∀ U : Set V,U.ncard<D.ncard → (G.induce Uᶜ).Connected)
    (A S R : List V) (once : (A++S++R).Nodup) (cover : ∀ x : V,x∈A++S++R)
    (removed : ∀ x : V,x∈S ↔ x∈D) (someA : A≠[]) (someR : R≠[])
    (split : ∀ x∈A,∀ y∈R,¬G.Adj x y)
    (minCore : ∀ x,d≤TwoPathExtension.degree G.Adj x)
    (minRows : ∀ x∈A.map embed,d≤ambient.degreeIn ((A.map embed)++(S.map embed)++(R.map embed)) x)
    (right : ambient.edgeCountIn ((S.map embed)++(R.map embed))≤f (S.length+R.length))
    (avoid : ¬ExteriorBlockReduction.ContainsExact ambient 35)
    (cost : f (S.length+R.length)+pairs (A.length+S.length)-pairs S.length-(h+1)≤f s)
    (ready : Ready A.length S.length R.length d h lower k) :
    ambient.edgeCountIn ((A.map embed)++(S.map embed)++(R.map embed))≤f s := by
  have charged : h<EvenSeparatorDeficit.deficit ambient (A.map embed) (S.map embed) := by
    by_contra! allowed
    exact avoid (cycle G ambient embed relation D minimal A S R once cover
      removed someA someR split minCore minRows allowed ready)
  have onceMapped : (A.map embed++S.map embed++R.map embed).Nodup := by
    simpa only [List.map_append] using once.map embed.injective
  have cross (x : Fin n) (hx : x∈A.map embed) (y : Fin n) (hy : y∈R.map embed) : ¬ambient.Adj x y := by
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
    exact fun e => split u hu v hv ((relation u v).2 e)
  have paid := EvenSeparatorDeficit.bound ambient _ _ _ onceMapped cross right charged
  exact paid.trans (by simpa only [List.length_append,List.length_map] using cost)

#print axioms cycle
#print axioms bound
end Erdos556External.C35FarCut
end

-- C35FarCutCells
section
namespace Erdos556External.C35FarCutCells
set_option autoImplicit false

private theorem ready {a t b d h lower k : Nat}
    (sizes : 3≤a ∧ (k=5 ∨ k=6) ∧ b<k*((d-t)+1) ∧ 2≤d-t)
    (mode : (lower=2 ∧ 4+h/(a-1)<t) ∨
      (lower=3 ∧ 12+h/(a-1)<t ∧ 6≤d-t ∧ b<6*(d-t)))
    (room : a+C35FarCut.reach k≤32 ∧ 32-a-lower+2≤t)
    (hamilton : ∀ z : Fin (a/2+1),d-t≤z.val → 2*h<(a-1-z.val)*z.val)
    (rank : ∀ j : Fin (32-a-lower),2*(h/(t-2-(32-a-lower)+j.val+1))+j.val<a-1) :
    C35FarCut.Ready a t b d h lower k := by
  refine ⟨sizes.1,sizes.2.1,sizes.2.2.1,sizes.2.2.2,mode,room.1,room.2,?_,?_⟩
  · intro z lower upper
    exact hamilton ⟨z,by omega⟩ lower
  intro j hj
  exact rank ⟨j,hj⟩

theorem order81_1 : C35FarCut.Ready 15 17 49 26 4 3 5 :=
  ready (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

#print axioms order81_1

theorem order82_2 : C35FarCut.Ready 16 17 49 25 12 2 6 :=
  ready (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

#print axioms order82_2

theorem order83_3 : C35FarCut.Ready 17 17 49 25 21 2 6 :=
  ready (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

#print axioms order83_3

theorem order85_4 : C35FarCut.Ready 18 16 51 27 20 2 5 :=
  ready (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

#print axioms order85_4

theorem order85_5 : C35FarCut.Ready 18 17 50 27 38 3 5 :=
  ready (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

#print axioms order85_5

theorem order85_6 : C35FarCut.Ready 19 17 49 27 40 2 5 :=
  ready (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

#print axioms order85_6

theorem order87_7 : C35FarCut.Ready 20 16 51 26 40 2 5 :=
  ready (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

#print axioms order87_7

end Erdos556External.C35FarCutCells
end

-- C35NearCut
section
/-! Use either the internal missing-edge budget or the complementary cross budget. -/
namespace Erdos556External.C35NearCut

open Erdos556 SimpleGraph RamseyC9 Finset SeparatorGeometry EvenSeparatorInsertion Even47Numerics
open scoped Classical BigOperators
universe u
set_option autoImplicit false

structure Ready (a t b d h j c contacts : Nat) : Prop where
  leftSize : 3≤a
  rightWide : b<contacts*((d-t)+1)
  degree : 5≤d-t
  select : contacts≤d-t+1
  contactRoom : 2*(contacts-1)+h/(a-1)<t
  pathRoom : a+2≤32
  cutRoom : 32-a-1+2+c≤t
  hamilton : ∀ z,d-t≤z → 2*z≤a → 2*j<(a-1-z)*z
  ranks : ∀ i,i<32-a-1 → 2*(h/(t-2-(32-a-1)+i+1))+i<a-1
  splitBudget : h≤j+c+1
  cross : a+3≤d-t+(a-c)
  bulk : ∀ q,1≤q → q≤2 → a+(32-a-q)+3≤2*(d-t+(32-a-q)+2)
  outer : (a+(32-a-1)+3≤2*a ∨ h≤j)

theorem cycle {V : Type u} [Fintype V] {n d h j c contacts : Nat}
    (G : SimpleGraph V) (ambient : Graph n) (embed : V ↪ Fin n)
    (relation : ∀ x y,G.Adj x y ↔ ambient.Adj (embed x) (embed y))
    (D : Set V) (minimal : ∀ U : Set V,U.ncard<D.ncard → (G.induce Uᶜ).Connected)
    (A S R : List V) (once : (A++S++R).Nodup) (cover : ∀ x : V,x∈A++S++R)
    (removed : ∀ x : V,x∈S ↔ x∈D) (nonemptyA : A≠[]) (nonemptyR : R≠[])
    (split : ∀ x∈A,∀ y∈R,¬G.Adj x y)
    (globalDegree : ∀ x,d≤TwoPathExtension.degree G.Adj x)
    (degreeRows : ∀ x∈A.map embed,
      d≤ambient.degreeIn ((A.map embed)++(S.map embed)++(R.map embed)) x)
    (fewDefects : EvenSeparatorDeficit.deficit ambient (A.map embed) (S.map embed)≤h)
    (ready : Ready A.length S.length R.length d h j c contacts) :
    ExteriorBlockReduction.ContainsExact ambient 35 := by
  classical
  obtain ⟨sides⟩ := C51ActualCutShores.locate G D A S R once cover removed nonemptyA nonemptyR split
  let B := sides.right
  let C := sides.left
  obtain ⟨ndAS,ndR,shores⟩ := List.nodup_append.mp once
  obtain ⟨ndA,ndS,cutApart⟩ := List.nodup_append.mp ndAS
  have dCard : D.ncard=S.length := by
    have identifies : D=(S.toFinset : Set V) := by ext x; simpa using (removed x).symm
    rw [identifies,Set.ncard_coe_finset,List.toFinset_card_of_nodup ndS]
  let L := (A.map embed).toFinset
  let T := (S.map embed).toFinset
  have lSize : L.card=A.length := by
    change ((A.map embed).toFinset).card=A.length
    rw [List.toFinset_card_of_nodup (ndA.map embed.injective),List.length_map]
  have tSize : T.card=S.length := by
    change ((S.map embed).toFinset).card=S.length
    rw [List.toFinset_card_of_nodup (ndS.map embed.injective),List.length_map]
  have ambientApart : Disjoint L T := by
    apply Finset.disjoint_left.mpr
    intro x xl xt
    obtain ⟨a,ha,ea⟩ := List.mem_map.mp (List.mem_toFinset.mp xl)
    obtain ⟨s,hs,es⟩ := List.mem_map.mp (List.mem_toFinset.mp xt)
    exact cutApart a ha s hs (embed.injective (ea.trans es.symm))
  have rOutside (z : B) : embed z.val.val∉L := by
    intro inside
    obtain ⟨a,ha,ea⟩ := List.mem_map.mp (List.mem_toFinset.mp inside)
    exact shores a (List.mem_append_left S ha) z.val.val (sides.rightOn z) (embed.injective ea)
  have mapLeft (z : C) : embed z.val.val∈L :=
    List.mem_toFinset.mpr (List.mem_map_of_mem (sides.leftOn z))
  have mapCut (z : D) : embed z.val∈T :=
    List.mem_toFinset.mpr (List.mem_map_of_mem ((removed z.val).2 z.property))
  have compare : L.toList.Perm (A.map embed) := by
    apply (List.perm_ext_iff_of_nodup L.nodup_toList (ndA.map embed.injective)).mpr
    intro x
    simp [L]
  have cross (x : Fin n) (hx : x∈A.map embed) (y : Fin n) (hy : y∈R.map embed) : ¬ambient.Adj x y := by
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
    exact fun e => split u hu v hv ((relation u v).2 e)
  let δ := d-S.length
  have minLeft (x : Fin n) (hx : x∈L) : δ≤ambient.degreeIn L.toList x := by
    have inA : x∈A.map embed := List.mem_toFinset.mp hx
    have low := degreeRows x inA
    have empty := CutEdgeBudget.degree_zero ambient (R.map embed) x (cross x inA)
    rw [ambient.degreeIn_append,ambient.degreeIn_append,empty,Nat.add_zero] at low
    have upper : ambient.degreeIn (S.map embed) x≤(S.map embed).length := List.countP_le_length
    have count : ambient.degreeIn L.toList x=ambient.degreeIn (A.map embed) x := compare.countP_eq _
    rw [count]
    simp only [List.length_map] at upper
    dsimp [δ]
    omega
  have minimumComponent (F : (G.induce Dᶜ).ConnectedComponent) (x : F) :
      δ≤@TwoPathExtension.degree F (Fintype.ofFinite F) F.toSimpleGraph.Adj x := by
    have high := component_degree_bound G D F x
    have low := globalDegree x.val.val
    dsimp [δ]
    omega
  have manyB := C51ActualCutShores.rightOrder sides ndR
  have smallB : Nat.card B<contacts*(δ+1) := manyB.trans_lt ready.rightWide
  have exactMissing : (EdgeDeficitBudget.missing ambient).edgeCountIn L.toList=
      (EdgeDeficitBudget.missing ambient).edgeCountIn (A.map embed) :=
    (EdgeDeficitBudget.missing ambient).edgeCountIn_perm compare
  have smallCross : (∑ x∈T,(missed ambient L x).card)≤h := by
    unfold EvenSeparatorDeficit.deficit at fewDefects
    exact (Nat.le_add_left _ _).trans fewDefects
  let φ : D ↪ Fin n := ⟨fun s=>embed s.val,embed.injective.comp Subtype.val_injective⟩
  have contactRoom : 2*(contacts-1)+h/(L.card-1)<D.ncard := by rw [lSize,dCard];exact ready.contactRoom
  have twoA : 2≤L.card := by rw [lSize]; have low := ready.leftSize; omega
  have portal := C43CutPortals.near G D B C sides.different minimal ambient L T φ
    mapCut twoA ready.select smallCross smallB (minimumComponent B) contactRoom
  obtain ⟨s,t,x,y,st,sx,ty,links,q,low,high,⟨back⟩⟩ := portal
  let r := 32-A.length-q
  have rLeast : r≤32-A.length-1 := by dsimp [r];omega
  have enoughA : 3≤L.card := by rw [lSize];exact ready.leftSize
  have enoughT : r+2+c≤T.card := by rw [tSize];have limit := ready.cutRoom;omega
  have room (i : Nat) (hi : i<r) : 2*(h/(T.card-2-r+i+1))+i<L.card-1 := by
    rw [lSize,tSize]
    have budget := ready.ranks i (hi.trans_le rLeast)
    have smaller : S.length-2-(32-A.length-1)+i+1≤S.length-2-r+i+1 := by omega
    have amount := Nat.div_le_div_left (a:=h) smaller (by omega)
    omega
  have neq : embed t.val≠embed s.val := fun eq => st (Subtype.ext (embed.injective eq.symm))
  have lead : Nonempty (LayerRoutes.Route ambient.Adj (L∪T).toList (L.card+r+1) (embed t.val) (embed s.val)) := by
    by_cases casesJ : (EdgeDeficitBudget.missing ambient).edgeCountIn L.toList≤j
    · have hamilton (z : Nat) (lo : δ≤z) (hi : 2*z≤L.card) :
          2*(EdgeDeficitBudget.missing ambient).edgeCountIn L.toList<(L.card-1-z)*z := by
        rw [lSize] at hi ⊢
        exact (Nat.mul_le_mul_left 2 casesJ).trans_lt (ready.hamilton z lo hi)
      exact C51RankedJoinPath.between ambient L T (embed t.val) (embed s.val)
        enoughA ambientApart (mapCut t) (mapCut s) neq (by omega)
        (by have high := ready.degree; change 5≤δ at high; omega) minLeft hamilton smallCross room links
    have budget : (∑ x∈T,(missed ambient L x).card)≤c := by
      change (EdgeDeficitBudget.missing ambient).edgeCountIn (A.map embed)+
        (∑ x∈T,(missed ambient L x).card)≤h at fewDefects
      have allowed := ready.splitBudget
      omega
    have cross : L.card+r+3≤δ+r+(L.card-c) := by
      rw [lSize]
      have base := ready.cross
      change A.length+3≤δ+(A.length-c) at base
      omega
    have bulk : L.card+r+3≤2*(δ+r+2) := by
      rw [lSize]
      exact ready.bulk q low high
    have outer : L.card+r+3≤2*L.card := by
      rw [lSize]
      have internal : (EdgeDeficitBudget.missing ambient).edgeCountIn L.toList≤h := by
        unfold EvenSeparatorDeficit.deficit at fewDefects
        omega
      have wide := ready.outer.resolve_right (by omega)
      omega
    exact C47ThinShoreClosure.between ambient L T (embed t.val) (embed s.val)
      (mapCut t) (mapCut s) neq ambientApart enoughT minLeft budget cross bulk outer
  obtain ⟨lead⟩ := lead
  have apart (z : B) : embed z.val.val∉L∪T := by
    intro inside
    rcases mem_union.mp inside with inL | inT
    · exact rOutside z inL
    obtain ⟨a,ha,equal⟩ := List.mem_map.mp (List.mem_toFinset.mp inT)
    exact z.val.property ((embed.injective equal) ▸ (removed a).1 ha)
  have length : L.card+r+1+(q+2)=35 := by
    have maxA := ready.pathRoom
    rw [lSize]
    dsimp [r]
    omega
  rw [←length]
  exact C47CutBridgeAssembly.closes G ambient embed (fun x y => (relation x y).1) D B (L∪T)
    s t st x y sx ty back lead apart (by omega)

theorem bound {V : Type u} [Fintype V] {n s d h j c contacts : Nat} {f : Nat → Nat}
    (G : SimpleGraph V) (ambient : Graph n) (embed : V ↪ Fin n)
    (relation : ∀ x y,G.Adj x y ↔ ambient.Adj (embed x) (embed y))
    (D : Set V) (minimal : ∀ U : Set V,U.ncard<D.ncard → (G.induce Uᶜ).Connected)
    (A S R : List V) (once : (A++S++R).Nodup) (cover : ∀ x : V,x∈A++S++R)
    (removed : ∀ x : V,x∈S ↔ x∈D) (someA : A≠[]) (someR : R≠[])
    (split : ∀ x∈A,∀ y∈R,¬G.Adj x y)
    (minCore : ∀ x,d≤TwoPathExtension.degree G.Adj x)
    (minRows : ∀ x∈A.map embed,d≤ambient.degreeIn ((A.map embed)++(S.map embed)++(R.map embed)) x)
    (right : ambient.edgeCountIn ((S.map embed)++(R.map embed))≤f (S.length+R.length))
    (avoid : ¬ExteriorBlockReduction.ContainsExact ambient 35)
    (cost : f (S.length+R.length)+pairs (A.length+S.length)-pairs S.length-(h+1)≤f s)
    (ready : Ready A.length S.length R.length d h j c contacts) :
    ambient.edgeCountIn ((A.map embed)++(S.map embed)++(R.map embed))≤f s := by
  have charged : h<EvenSeparatorDeficit.deficit ambient (A.map embed) (S.map embed) := by
    by_contra! allowed
    exact avoid (cycle G ambient embed relation D minimal A S R once cover
      removed someA someR split minCore minRows allowed ready)
  have onceMapped : (A.map embed++S.map embed++R.map embed).Nodup := by
    simpa only [List.map_append] using once.map embed.injective
  have cross (x : Fin n) (hx : x∈A.map embed) (y : Fin n) (hy : y∈R.map embed) : ¬ambient.Adj x y := by
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
    exact fun e => split u hu v hv ((relation u v).2 e)
  have paid := EvenSeparatorDeficit.bound ambient _ _ _ onceMapped cross right charged
  exact paid.trans (by simpa only [List.length_append,List.length_map] using cost)

#print axioms cycle
#print axioms bound
end Erdos556External.C35NearCut
end

-- C35NearCutCells
section
namespace Erdos556External.C35NearCutCells
set_option autoImplicit false

private theorem ready {a t b d h j c contacts : Nat}
    (size : 3≤a ∧ b<contacts*((d-t)+1) ∧ 5≤d-t ∧ contacts≤d-t+1)
    (room : 2*(contacts-1)+h/(a-1)<t ∧ a+2≤32 ∧ 32-a-1+2+c≤t)
    (hamilton : ∀ z : Fin (a/2+1),d-t≤z.val → 2*j<(a-1-z.val)*z.val)
    (rank : ∀ i : Fin (32-a-1),2*(h/(t-2-(32-a-1)+i.val+1))+i.val<a-1)
    (budgets : h≤j+c+1 ∧ a+3≤d-t+(a-c) ∧ (a+(32-a-1)+3≤2*a ∨ h≤j))
    (bulk : ∀ q : Fin 3,1≤q.val → a+(32-a-q.val)+3≤2*(d-t+(32-a-q.val)+2)) :
    C35NearCut.Ready a t b d h j c contacts := by
  refine ⟨size.1,size.2.1,size.2.2.1,size.2.2.2,room.1,room.2.1,room.2.2,?_,?_,budgets.1,budgets.2.1,?_,budgets.2.2⟩
  · intro z lo hi
    exact hamilton ⟨z,by omega⟩ lo
  · intro i hi
    exact rank ⟨i,hi⟩
  intro q lo hi
  exact bulk ⟨q,by omega⟩ lo

theorem order71_1 : C35NearCut.Ready 25 13 33 26 65 65 0 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order71_1

theorem order71_2 : C35NearCut.Ready 23 15 33 26 65 60 4 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order71_2

theorem order72_3 : C35NearCut.Ready 25 14 33 26 78 71 6 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order72_3

theorem order73_4 : C35NearCut.Ready 24 15 34 26 68 65 2 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order73_4

theorem order74_5 : C35NearCut.Ready 23 16 35 25 62 58 3 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order74_5

theorem order76_6 : C35NearCut.Ready 22 17 37 25 55 51 3 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order76_6

theorem order77_7 : C35NearCut.Ready 22 17 38 25 52 51 0 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order77_7

theorem order82_8 : C35NearCut.Ready 17 17 48 25 13 13 0 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order82_8

theorem order83_9 : C35NearCut.Ready 18 17 48 25 23 23 0 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order83_9

theorem order83_10 : C35NearCut.Ready 19 17 47 25 27 27 0 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order83_10

theorem order84_11 : C35NearCut.Ready 19 17 48 25 34 34 0 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order84_11

theorem order84_12 : C35NearCut.Ready 20 17 47 25 39 39 0 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order84_12

theorem order84_13 : C35NearCut.Ready 21 17 46 25 46 46 0 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order84_13

theorem order84_14 : C35NearCut.Ready 22 17 45 25 55 51 3 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order84_14

theorem order85_15 : C35NearCut.Ready 21 17 47 27 50 49 0 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order85_15

theorem order85_16 : C35NearCut.Ready 22 17 46 27 58 54 3 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order85_16

theorem order86_17 : C35NearCut.Ready 20 16 50 25 32 32 0 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order86_17

theorem order86_18 : C35NearCut.Ready 17 17 52 25 6 6 0 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order86_18

theorem order88_19 : C35NearCut.Ready 22 16 50 26 55 54 0 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order88_19

theorem order88_20 : C35NearCut.Ready 23 16 49 26 61 59 1 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order88_20

theorem order88_21 : C35NearCut.Ready 17 17 54 26 6 6 0 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order88_21

theorem order89_22 : C35NearCut.Ready 17 17 55 26 6 6 0 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order89_22

theorem order89_23 : C35NearCut.Ready 21 17 51 26 48 48 0 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order89_23

theorem order90_24 : C35NearCut.Ready 17 17 56 26 6 6 0 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order90_24

theorem order90_25 : C35NearCut.Ready 21 17 52 26 48 48 0 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order90_25

theorem order91_26 : C35NearCut.Ready 24 15 52 26 66 65 0 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order91_26

theorem order91_27 : C35NearCut.Ready 17 17 57 26 5 5 0 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order91_27

theorem order91_28 : C35NearCut.Ready 21 17 53 26 48 48 0 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order91_28

theorem order91_29 : C35NearCut.Ready 16 18 57 26 12 12 0 7 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order91_29

theorem order91_30 : C35NearCut.Ready 17 18 56 26 22 22 0 7 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order91_30

theorem order92_31 : C35NearCut.Ready 22 17 53 27 60 54 5 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order92_31

theorem order93_32 : C35NearCut.Ready 22 17 54 27 59 54 4 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order93_32

theorem order94_33 : C35NearCut.Ready 22 17 55 27 58 54 3 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order94_33

theorem order95_34 : C35NearCut.Ready 22 17 56 27 57 54 2 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order95_34

theorem order97_35 : C35NearCut.Ready 23 17 57 28 66 60 5 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order97_35

theorem order98_36 : C35NearCut.Ready 23 17 58 28 63 60 2 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order98_36

theorem order104_37 : C35NearCut.Ready 17 19 68 29 6 6 0 7 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order104_37

theorem order104_38 : C35NearCut.Ready 21 19 64 29 57 49 7 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order104_38

theorem order104_39 : C35NearCut.Ready 16 20 68 29 12 12 0 7 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order104_39

theorem order104_40 : C35NearCut.Ready 17 20 67 29 23 23 0 7 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order104_40

theorem order108_41 : C35NearCut.Ready 17 20 71 30 7 7 0 7 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order108_41

theorem order109_42 : C35NearCut.Ready 17 20 72 30 4 4 0 7 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order109_42

theorem order109_43 : C35NearCut.Ready 16 21 72 30 10 10 0 8 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order109_43

theorem order109_44 : C35NearCut.Ready 17 21 71 30 21 21 0 8 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order109_44

theorem order113_45 : C35NearCut.Ready 17 21 75 31 6 6 0 7 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order113_45

theorem order114_46 : C35NearCut.Ready 17 21 76 31 3 3 0 7 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order114_46

theorem order114_47 : C35NearCut.Ready 16 22 76 31 9 9 0 8 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order114_47

theorem order114_48 : C35NearCut.Ready 17 22 75 31 20 20 0 8 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order114_48

theorem order118_49 : C35NearCut.Ready 17 22 79 32 6 6 0 8 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order118_49

theorem order119_50 : C35NearCut.Ready 17 22 80 32 3 3 0 8 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order119_50

theorem order119_51 : C35NearCut.Ready 16 23 80 32 9 9 0 9 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order119_51

theorem order119_52 : C35NearCut.Ready 17 23 79 32 20 20 0 8 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order119_52

theorem order123_53 : C35NearCut.Ready 17 23 83 33 6 6 0 8 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order123_53

theorem order124_54 : C35NearCut.Ready 17 23 84 33 3 3 0 8 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order124_54

theorem order124_55 : C35NearCut.Ready 16 24 84 33 9 9 0 9 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order124_55

theorem order124_56 : C35NearCut.Ready 17 24 83 33 20 20 0 9 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order124_56

theorem order128_57 : C35NearCut.Ready 17 24 87 34 6 6 0 8 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order128_57

end Erdos556External.C35NearCutCells
end

-- C35PackedPaid
section
/-! A whole cut can be paid by joining a short component path to a ranked
Hamiltonian path in the other shore. -/
namespace Erdos556External.C35PackedPaid

open Erdos556 SimpleGraph RamseyC9 Finset SeparatorGeometry EvenSeparatorInsertion Even47Numerics
open scoped Classical BigOperators
universe u
set_option autoImplicit false

def reach (tracks b : Nat) : Nat := tracks+(b-(tracks+tracks))/tracks

structure Ready (a t b d h tracks : Nat) : Prop where
  leftSize : 3≤a
  positive : 0<tracks
  start : tracks+tracks≤d-t+1
  portRoom : tracks+tracks+h/(a-1)≤t
  pathRoom : a+reach tracks b≤32
  cutRoom : 32-a-tracks+2≤t
  hamilton : ∀ z,d-t≤z → 2*z≤a → 2*h<(a-1-z)*z
  ranks : ∀ j,j<32-a-tracks → 2*(h/(t-2-(32-a-tracks)+j+1))+j<a-1

theorem cycle {V : Type u} [Fintype V] {n d h tracks : Nat}
    (G : SimpleGraph V) (ambient : Graph n) (embed : V ↪ Fin n)
    (relation : ∀ x y,G.Adj x y ↔ ambient.Adj (embed x) (embed y))
    (D : Set V) (minimal : ∀ U : Set V,U.ncard<D.ncard → (G.induce Uᶜ).Connected)
    (A S R : List V) (once : (A++S++R).Nodup) (cover : ∀ x : V,x∈A++S++R)
    (removed : ∀ x : V,x∈S ↔ x∈D) (nonemptyA : A≠[]) (nonemptyR : R≠[])
    (split : ∀ x∈A,∀ y∈R,¬G.Adj x y)
    (globalDegree : ∀ x,d≤TwoPathExtension.degree G.Adj x)
    (degreeRows : ∀ x∈A.map embed,
      d≤ambient.degreeIn ((A.map embed)++(S.map embed)++(R.map embed)) x)
    (fewDefects : EvenSeparatorDeficit.deficit ambient (A.map embed) (S.map embed)≤h)
    (ready : Ready A.length S.length R.length d h tracks) :
    ExteriorBlockReduction.ContainsExact ambient 35 := by
  classical
  obtain ⟨sides⟩ := C51ActualCutShores.locate G D A S R once cover removed nonemptyA nonemptyR split
  let B := sides.right
  let C := sides.left
  obtain ⟨ndAS,ndR,shores⟩ := List.nodup_append.mp once
  obtain ⟨ndA,ndS,cutApart⟩ := List.nodup_append.mp ndAS
  have dCard : D.ncard=S.length := by
    have identifies : D=(S.toFinset : Set V) := by ext x; simpa using (removed x).symm
    rw [identifies,Set.ncard_coe_finset,List.toFinset_card_of_nodup ndS]
  let L := (A.map embed).toFinset
  let T := (S.map embed).toFinset
  have lSize : L.card=A.length := by
    change ((A.map embed).toFinset).card=A.length
    rw [List.toFinset_card_of_nodup (ndA.map embed.injective),List.length_map]
  have tSize : T.card=S.length := by
    change ((S.map embed).toFinset).card=S.length
    rw [List.toFinset_card_of_nodup (ndS.map embed.injective),List.length_map]
  have ambientApart : Disjoint L T := by
    apply Finset.disjoint_left.mpr
    intro x xl xt
    obtain ⟨a,ha,ea⟩ := List.mem_map.mp (List.mem_toFinset.mp xl)
    obtain ⟨s,hs,es⟩ := List.mem_map.mp (List.mem_toFinset.mp xt)
    exact cutApart a ha s hs (embed.injective (ea.trans es.symm))
  have rOutside (z : B) : embed z.val.val∉L := by
    intro inside
    obtain ⟨a,ha,ea⟩ := List.mem_map.mp (List.mem_toFinset.mp inside)
    exact shores a (List.mem_append_left S ha) z.val.val (sides.rightOn z) (embed.injective ea)
  have mapLeft (z : C) : embed z.val.val∈L :=
    List.mem_toFinset.mpr (List.mem_map_of_mem (sides.leftOn z))
  have mapCut (z : D) : embed z.val∈T :=
    List.mem_toFinset.mpr (List.mem_map_of_mem ((removed z.val).2 z.property))
  have compare : L.toList.Perm (A.map embed) := by
    apply (List.perm_ext_iff_of_nodup L.nodup_toList (ndA.map embed.injective)).mpr
    intro x
    simp [L]
  have cross (x : Fin n) (hx : x∈A.map embed) (y : Fin n) (hy : y∈R.map embed) : ¬ambient.Adj x y := by
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
    exact fun e => split u hu v hv ((relation u v).2 e)
  let δ := d-S.length
  have minLeft (x : Fin n) (hx : x∈L) : δ≤ambient.degreeIn L.toList x := by
    have inA : x∈A.map embed := List.mem_toFinset.mp hx
    have low := degreeRows x inA
    have empty := CutEdgeBudget.degree_zero ambient (R.map embed) x (cross x inA)
    rw [ambient.degreeIn_append,ambient.degreeIn_append,empty,Nat.add_zero] at low
    have upper : ambient.degreeIn (S.map embed) x≤(S.map embed).length := List.countP_le_length
    have count : ambient.degreeIn L.toList x=ambient.degreeIn (A.map embed) x := compare.countP_eq _
    rw [count]
    simp only [List.length_map] at upper
    dsimp [δ]
    omega
  have minimumComponent (F : (G.induce Dᶜ).ConnectedComponent) (x : F) :
      δ≤@TwoPathExtension.degree F (Fintype.ofFinite F) F.toSimpleGraph.Adj x := by
    have high := component_degree_bound G D F x
    have low := globalDegree x.val.val
    dsimp [δ]
    omega
  have manyB := C51ActualCutShores.rightOrder sides ndR
  have smallMissing : (EdgeDeficitBudget.missing ambient).edgeCountIn L.toList≤h := by
    have counted := (EdgeDeficitBudget.missing ambient).edgeCountIn_perm compare
    unfold EvenSeparatorDeficit.deficit at fewDefects
    omega
  have smallCross : (∑ x∈T,(missed ambient L x).card)≤h := by
    unfold EvenSeparatorDeficit.deficit at fewDefects
    exact (Nat.le_add_left _ _).trans fewDefects
  let φ : D ↪ Fin n := ⟨fun s=>embed s.val,embed.injective.comp Subtype.val_injective⟩
  have twoA : 2≤L.card := by rw [lSize]; have low := ready.leftSize; omega
  have space : tracks+tracks+h/(L.card-1)≤D.ncard := by rw [lSize,dCard]; exact ready.portRoom
  have portal : C43CutPortals.Portal B ambient L φ tracks (reach tracks R.length) :=
    C41CutPortals.pack G D B minimal ambient L T φ mapCut twoA smallCross manyB
      (minimumComponent B) ready.positive ready.start space
  obtain ⟨s,t,x,y,st,sx,ty,links,q,low,high,⟨back⟩⟩ := portal
  let r := 32-A.length-q
  have rLeast : r≤32-A.length-tracks := by dsimp [r];omega
  have enoughA : 3≤L.card := by rw [lSize];exact ready.leftSize
  have enoughT : r+2≤T.card := by rw [tSize];exact (Nat.add_le_add_right rLeast 2).trans ready.cutRoom
  have hamilton (z : Nat) (lo : δ≤z) (hi : 2*z≤L.card) :
      2*(EdgeDeficitBudget.missing ambient).edgeCountIn L.toList<(L.card-1-z)*z := by
    rw [lSize] at hi ⊢
    exact (Nat.mul_le_mul_left 2 smallMissing).trans_lt (ready.hamilton z lo hi)
  have room (i : Nat) (hi : i<r) : 2*(h/(T.card-2-r+i+1))+i<L.card-1 := by
    rw [lSize,tSize]
    have budget := ready.ranks i (hi.trans_le rLeast)
    have smaller : S.length-2-(32-A.length-tracks)+i+1≤S.length-2-r+i+1 := by omega
    have amount := Nat.div_le_div_left (a:=h) smaller (by omega)
    omega
  have neq : embed t.val≠embed s.val := fun eq => st (Subtype.ext (embed.injective eq.symm))
  obtain ⟨lead⟩ := C51RankedJoinPath.between ambient L T (embed t.val) (embed s.val)
    enoughA ambientApart (mapCut t) (mapCut s) neq enoughT
    (show 1≤δ by have h₁ := ready.positive; have h₂ := ready.start; dsimp [δ]; omega) minLeft hamilton smallCross room links
  have apart (z : B) : embed z.val.val∉L∪T := by
    intro inside
    rcases mem_union.mp inside with inL | inT
    · exact rOutside z inL
    obtain ⟨a,ha,equal⟩ := List.mem_map.mp (List.mem_toFinset.mp inT)
    exact z.val.property ((embed.injective equal) ▸ (removed a).1 ha)
  have length : L.card+r+1+(q+2)=35 := by
    have maxA := ready.pathRoom
    rw [lSize]
    dsimp [r]
    omega
  rw [←length]
  exact C47CutBridgeAssembly.closes G ambient embed (fun x y => (relation x y).1) D B (L∪T)
    s t st x y sx ty back lead apart (by omega)

theorem bound {V : Type u} [Fintype V] {n s d h tracks : Nat} {f : Nat → Nat}
    (G : SimpleGraph V) (ambient : Graph n) (embed : V ↪ Fin n)
    (relation : ∀ x y,G.Adj x y ↔ ambient.Adj (embed x) (embed y))
    (D : Set V) (minimal : ∀ U : Set V,U.ncard<D.ncard → (G.induce Uᶜ).Connected)
    (A S R : List V) (once : (A++S++R).Nodup) (cover : ∀ x : V,x∈A++S++R)
    (removed : ∀ x : V,x∈S ↔ x∈D) (someA : A≠[]) (someR : R≠[])
    (split : ∀ x∈A,∀ y∈R,¬G.Adj x y)
    (minCore : ∀ x,d≤TwoPathExtension.degree G.Adj x)
    (minRows : ∀ x∈A.map embed,d≤ambient.degreeIn ((A.map embed)++(S.map embed)++(R.map embed)) x)
    (right : ambient.edgeCountIn ((S.map embed)++(R.map embed))≤f (S.length+R.length))
    (avoid : ¬ExteriorBlockReduction.ContainsExact ambient 35)
    (cost : f (S.length+R.length)+pairs (A.length+S.length)-pairs S.length-(h+1)≤f s)
    (ready : Ready A.length S.length R.length d h tracks) :
    ambient.edgeCountIn ((A.map embed)++(S.map embed)++(R.map embed))≤f s := by
  have charged : h<EvenSeparatorDeficit.deficit ambient (A.map embed) (S.map embed) := by
    by_contra! allowed
    exact avoid (cycle G ambient embed relation D minimal A S R once cover
      removed someA someR split minCore minRows allowed ready)
  have onceMapped : (A.map embed++S.map embed++R.map embed).Nodup := by
    simpa only [List.map_append] using once.map embed.injective
  have cross (x : Fin n) (hx : x∈A.map embed) (y : Fin n) (hy : y∈R.map embed) : ¬ambient.Adj x y := by
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
    exact fun e => split u hu v hv ((relation u v).2 e)
  have paid := EvenSeparatorDeficit.bound ambient _ _ _ onceMapped cross right charged
  exact paid.trans (by simpa only [List.length_append,List.length_map] using cost)

#print axioms cycle
#print axioms bound
end Erdos556External.C35PackedPaid
end

-- C35PackedCells
section
namespace Erdos556External.C35PackedCells
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

private theorem ready {a t b d h tracks : Nat}
    (bounds : 3≤a ∧ 0<tracks ∧ tracks+tracks≤d-t+1 ∧ tracks+tracks+h/(a-1)≤t ∧
      a+C35PackedPaid.reach tracks b≤32 ∧ 32-a-tracks+2≤t)
    (hamilton : ∀ z : Fin (a/2+1),d-t≤z.val → 2*h<(a-1-z.val)*z.val)
    (rank : ∀ j : Fin (32-a-tracks),2*(h/(t-2-(32-a-tracks)+j.val+1))+j.val<a-1) :
    C35PackedPaid.Ready a t b d h tracks := by
  obtain ⟨left,positive,stock,ports,length,space⟩ := bounds
  refine ⟨left,positive,stock,ports,length,space,?_,?_⟩
  · intro z lo hi
    exact hamilton ⟨z,by omega⟩ lo
  intro j hj
  exact rank ⟨j,hj⟩

theorem order81_1 : C35PackedPaid.Ready 14 17 50 26 6 5 :=
  ready (by decide +kernel) (by decide +kernel) (by decide +kernel)

#print axioms order81_1

theorem order82_2 : C35PackedPaid.Ready 15 17 50 25 13 3 :=
  ready (by decide +kernel) (by decide +kernel) (by decide +kernel)

#print axioms order82_2

theorem order83_3 : C35PackedPaid.Ready 16 17 50 25 21 4 :=
  ready (by decide +kernel) (by decide +kernel) (by decide +kernel)

#print axioms order83_3

theorem order84_4 : C35PackedPaid.Ready 17 17 50 25 30 4 :=
  ready (by decide +kernel) (by decide +kernel) (by decide +kernel)

#print axioms order84_4

theorem order91_5 : C35PackedPaid.Ready 15 18 58 26 3 4 :=
  ready (by decide +kernel) (by decide +kernel) (by decide +kernel)

#print axioms order91_5

theorem order104_6 : C35PackedPaid.Ready 15 20 69 29 2 5 :=
  ready (by decide +kernel) (by decide +kernel) (by decide +kernel)

#print axioms order104_6

theorem order109_7 : C35PackedPaid.Ready 15 21 73 30 0 5 :=
  ready (by decide +kernel) (by decide +kernel) (by decide +kernel)

#print axioms order109_7

end Erdos556External.C35PackedCells
end

-- C35CycleClosure
section
namespace Erdos556External.C35CycleClosure
open SimpleGraph Erdos556.OddWindows PathExtension
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 4500000
universe u

macro "diracCycleFact%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.DiracActualCycle
    `Erdos556External.DiracActualCycle.closed_order))

private theorem endpoint_chords {V : Type u} [Fintype V] {G : SimpleGraph V} {p : Nat}
    (P : Path G.Adj (p+1)) (onto : Function.Surjective P.vertex)
    (dense : p+1≤TwoPathExtension.degree G.Adj (P.vertex ⟨0,by omega⟩)+
      TwoPathExtension.degree G.Adj (P.vertex ⟨p,by omega⟩)) :
    ∃ i : Fin p, G.Adj (P.vertex ⟨p,by omega⟩) (P.vertex i.castSucc) ∧
      G.Adj (P.vertex ⟨0,by omega⟩) (P.vertex i.succ) := by
  classical
  let x := P.vertex ⟨0,by omega⟩
  let y := P.vertex ⟨p,by omega⟩
  let A := {i : Fin p // G.Adj y (P.vertex i.castSucc)}
  let B := {i : Fin p // G.Adj x (P.vertex i.succ)}
  let f : A → {v // G.Adj y v} := fun i => ⟨P.vertex i.val.castSucc,i.property⟩
  let g : B → {v // G.Adj x v} := fun i => ⟨P.vertex i.val.succ,i.property⟩
  have fOne : Function.Injective f := by
    intro a b equal
    have indices := P.injective (congrArg Subtype.val equal)
    have values := congrArg (fun i : Fin (p+1) => i.val) indices
    exact Subtype.ext (Fin.ext values)
  have gOne : Function.Injective g := by
    intro a b equal
    have indices := P.injective (congrArg Subtype.val equal)
    have value := congrArg Fin.val indices
    exact Subtype.ext (Fin.ext (by change a.val.val+1=b.val.val+1 at value;omega))
  have fOnto : Function.Surjective f := by
    intro v
    obtain ⟨i,atI⟩ := onto v.val
    have before : i.val<p := by
      by_contra no
      have same : i=(⟨p,by omega⟩ : Fin (p+1)) := Fin.ext (by change i.val=p;have := i.isLt;omega)
      have endpoint : y=v.val := (congrArg P.vertex same.symm).trans atI
      have edge := v.property
      change G.Adj y v.val at edge
      rw [←endpoint] at edge
      exact G.irrefl edge
    let j : Fin p := ⟨i.val,before⟩
    have same : j.castSucc=i := Fin.ext rfl
    have endpoint : P.vertex j.castSucc=v.val := (congrArg P.vertex same).trans atI
    exact ⟨⟨j,endpoint.symm ▸ v.property⟩,Subtype.ext endpoint⟩
  have gOnto : Function.Surjective g := by
    intro v
    obtain ⟨i,atI⟩ := onto v.val
    have after : Nat.succ 0 ≤ i.val := by
      by_contra no
      have same : i=(⟨0,by omega⟩ : Fin (p+1)) := Fin.ext (by change i.val=0;omega)
      have endpoint : x=v.val := (congrArg P.vertex same.symm).trans atI
      have edge := v.property
      change G.Adj x v.val at edge
      rw [←endpoint] at edge
      exact G.irrefl edge
    let j : Fin p := ⟨i.val-1,by have := i.isLt;omega⟩
    have next : j.succ=i := Fin.ext (by change i.val-1+1=i.val;omega)
    have endpoint : P.vertex j.succ=v.val := (congrArg P.vertex next).trans atI
    exact ⟨⟨j,endpoint.symm ▸ v.property⟩,Subtype.ext endpoint⟩
  have first : Fintype.card A=TwoPathExtension.degree G.Adj y :=
    Fintype.card_congr (Equiv.ofBijective f ⟨fOne,fOnto⟩)
  have last : Fintype.card B=TwoPathExtension.degree G.Adj x :=
    Fintype.card_congr (Equiv.ofBijective g ⟨gOne,gOnto⟩)
  by_contra absent
  let sum : A⊕B → Fin p := Sum.elim Subtype.val Subtype.val
  have once : Function.Injective sum := by
    rintro (a|b) (a'|b') same
    · exact congrArg Sum.inl (Subtype.ext same)
    · change a.val=b'.val at same
      exact False.elim (absent ⟨a.val,a.property,same.symm ▸ b'.property⟩)
    · change b.val=a'.val at same
      exact False.elim (absent ⟨a'.val,a'.property,same ▸ b.property⟩)
    · exact congrArg Sum.inr (Subtype.ext same)
  have count := Fintype.card_le_of_injective sum once
  rw [Fintype.card_sum,Fintype.card_fin,first,last] at count
  change p+1≤TwoPathExtension.degree G.Adj x+TwoPathExtension.degree G.Adj y at dense
  omega

def CycleOrder {V : Type u} (G : SimpleGraph V) : Prop :=
  ∃ rim : Fin 35 → V, Function.Injective rim ∧ ∀ i,G.Adj (rim i) (rim (i+1))

private theorem pull {V : Type u} [Fintype V] (G : SimpleGraph V)
    (size : Fintype.card V=35) {u v : V} (distinct : u≠v)
    (density : 35≤G.degree u+G.degree v)
    (cycle : CycleOrder ((closureOreFact% Erdos556External.HamiltonConnectedOre.addLink) G distinct)) :
    CycleOrder G := by
  classical
  obtain ⟨rim,once,edge⟩ := cycle
  by_cases ready : ∀ i : Fin 35,G.Adj (rim i) (rim (i+1))
  · exact ⟨rim,once,ready⟩
  push Not at ready
  obtain ⟨gap,missing⟩ := ready
  have endpoints (i : Fin 35) (absent : ¬G.Adj (rim i) (rim (i+1))) :
      (rim i=u ∧ rim (i+1)=v) ∨ (rim i=v ∧ rim (i+1)=u) := by
    have enlarged := edge i
    change G.Adj (rim i) (rim (i+1)) ∨ _ at enlarged
    exact enlarged.resolve_left absent
  have noDouble (i : Fin 35) : i+1+1≠i := by
    intro same
    have value := congrArg Fin.val same
    simp only [Fin.val_add] at value
    have below := i.isLt
    change ((i.val+1)%35+1)%35=i.val at value
    omega
  have unique (i : Fin 35) (absent : ¬G.Adj (rim i) (rim (i+1))) : i=gap := by
    rcases endpoints i absent with ⟨start,finish⟩|⟨start,finish⟩ <;>
      rcases endpoints gap missing with ⟨x,y⟩|⟨x,y⟩
    · exact once (start.trans x.symm)
    · exact False.elim (noDouble gap (by rw [←once (start.trans y.symm),once (finish.trans x.symm)]))
    · exact False.elim (noDouble gap (by rw [←once (start.trans y.symm),once (finish.trans x.symm)]))
    exact once (start.trans x.symm)
  let rotation (j : Fin 35) := (gap+1)+j
  have rotationOnce : Function.Injective rotation := by
    intro x y same
    exact add_left_cancel same
  have goesBack : rotation 34=gap := by
    dsimp [rotation]
    rw [add_assoc,show (1:Fin 35)+34=0 by decide,add_zero]
  let P : Path G.Adj (34+1) := {
    vertex := rim ∘ rotation
    injective := once.comp rotationOnce
    step := by
      intro i
      have step : rotation i.succ=rotation i.castSucc+1 := by
        rw [show i.succ=(i.castSucc : Fin 35)+1 by
          apply Fin.ext
          rw [Fin.val_add]
          exact (Nat.mod_eq_of_lt (by have := i.isLt;omega)).symm]
        exact (add_assoc _ _ _).symm
      change G.Adj (rim (rotation i.castSucc)) (rim (rotation i.succ))
      rw [step]
      by_contra no
      have same := rotationOnce ((unique _ no).trans goesBack.symm)
      have value := congrArg Fin.val same
      change i.val=34 at value
      have below := i.isLt
      omega }
  have onto : Function.Surjective P.vertex := by
    exact ((Fintype.bijective_iff_injective_and_card _).mpr ⟨P.injective,by simp [size]⟩).2
  have sum : 35≤TwoPathExtension.degree G.Adj (P.vertex 0)+
      TwoPathExtension.degree G.Adj (P.vertex 34) := by
    have partition (x : V) : TwoPathExtension.degree G.Adj x=G.degree x :=
      (G.card_neighborSet_eq_degree x)
    rw [partition,partition]
    change 35≤G.degree (rim (rotation 0))+G.degree (rim (rotation 34))
    rw [goesBack,show rotation 0=gap+1 by simp [rotation]]
    rcases endpoints gap missing with ⟨x,y⟩|⟨x,y⟩ <;> rw [x,y] <;> omega
  obtain ⟨j,near,far⟩ := endpoint_chords P onto sum
  obtain ⟨Q,closes⟩ := diracCycleFact% P j near far
  refine ⟨Q.vertex,Q.injective,?_⟩
  intro i
  by_cases last : i.val=34
  · have equal : i=34 := Fin.ext last
    subst i
    exact closes
  let k : Fin 34 := ⟨i.val,by have := i.isLt;omega⟩
  have left : k.castSucc=i := Fin.ext rfl
  have right : k.succ=i+1 := by
    apply Fin.ext
    rw [Fin.val_add]
    exact (Nat.mod_eq_of_lt (by have := i.isLt;omega)).symm
  have link : G.Adj (Q.vertex k.castSucc) (Q.vertex k.succ) := Q.step k
  rwa [left,right] at link

theorem complete {V : Type u} [Fintype V] (G : SimpleGraph V)
    (size : Fintype.card V=35)
    (choose_edge : ∀ H : SimpleGraph V,G≤H → (¬ ∀ x y : V,x≠y → H.Adj x y) →
      ∃ u v : V,u≠v ∧ ¬H.Adj u v ∧ 35≤H.degree u+H.degree v) : CycleOrder G := by
  classical
  let capacity := (⊤ : SimpleGraph V).edgeFinset.card
  have descend : ∀ k,∀ H : SimpleGraph V,G≤H → capacity-H.edgeFinset.card=k → CycleOrder H := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro H covered missingCount
      by_cases full : ∀ x y : V,x≠y → H.Adj x y
      · let index : Fin 35 ≃ V := (Fin.castOrderIso size.symm).toEquiv.trans (Fintype.equivFin V).symm
        exact ⟨index,index.injective,fun i=>full _ _ (fun same=>by
          have equal := congrArg Fin.val (index.injective same)
          rw [Fin.val_add] at equal
          change i.val=(i.val+1)%35 at equal
          have := i.isLt
          omega)⟩
      obtain ⟨u,v,distinct,missing,sum⟩ := choose_edge H covered full
      let J := (closureOreFact% Erdos556External.HamiltonConnectedOre.addLink) H distinct
      have sub : H≤J := fun _ _ edge=>Or.inl edge
      have newEdge : J.Adj u v := Or.inr (Or.inl ⟨rfl,rfl⟩)
      have strictly : H<J := lt_of_le_not_ge sub (fun reverse=>missing (reverse newEdge))
      have grew := Finset.card_lt_card (edgeFinset_strict_mono strictly)
      have cap : J.edgeFinset.card≤capacity := Finset.card_le_card (edgeFinset_mono le_top)
      have smaller : capacity-J.edgeFinset.card<k := by omega
      exact pull H size distinct sum (ih _ smaller J (covered.trans sub) rfl)
  exact descend _ G le_rfl rfl

#print axioms complete
end Erdos556External.C35CycleClosure
end

-- C35LocalPaid
section
namespace Erdos556External.C35LocalPaid
open RamseyC9 Finset Even47Numerics EvenSeparatorInsertion
open scoped Classical BigOperators
set_option autoImplicit false

private theorem transport {n : Nat} (A : List (Fin n)) (unique : A.Nodup) :
    A.toFinset.toList.Perm A := by
  apply (List.perm_ext_iff_of_nodup A.toFinset.nodup_toList unique).mpr
  intro x
  simp

theorem bound {n d budget capB : Nat} (G : Graph n) (A S B : List (Fin n))
    (unique : (A++S++B).Nodup) (separation : ∀ x∈A,∀ y∈B,¬G.Adj x y)
    (degree : ∀ x∈A,d≤G.degreeIn (A++S++B) x)
    (checked : C46ClosureNumbers.Numeric 35 A.length (35-A.length) S.length d budget)
    (right : G.edgeCountIn (S++B)≤capB) (absent : ¬ExteriorBlockReduction.ContainsExact G 35) :
    G.edgeCountIn (A++S++B)≤capB+pairs (A++S).length-pairs S.length-(budget+1) := by
  classical
  obtain ⟨distinctA,distinctS,apart⟩ := List.nodup_append.mp (List.nodup_append.mp unique).1
  let U := A.toFinset
  let V := S.toFinset
  let r := 35-A.length
  have sizeU : U.card=A.length := List.toFinset_card_of_nodup distinctA
  have sizeV : V.card=S.length := List.toFinset_card_of_nodup distinctS
  have separate : Disjoint U V := by
    apply disjoint_left.mpr
    intro x xA xS
    exact apart x (List.mem_toFinset.mp xA) x (List.mem_toFinset.mp xS) rfl
  have sameUnion : (U∪V).toList.Perm (A++S) := by
    apply (List.perm_ext_iff_of_nodup (U∪V).nodup_toList (List.nodup_append.mp unique).1).mpr
    intro x
    simp [U,V]
  have minimum (x : Fin n) (inside : x∈U) : d≤G.degreeIn (U∪V).toList x := by
    have inA := List.mem_toFinset.mp inside
    have known := degree x inA
    rw [G.degreeIn_append,CutEdgeBudget.degree_zero G B x (separation x inA),Nat.add_zero] at known
    have same : G.degreeIn (U∪V).toList x=G.degreeIn (A++S) x := sameUnion.countP_eq _
    rwa [same]
  apply EvenSeparatorDeficit.bound G A S B unique separation right
  by_contra! few
  change (EdgeDeficitBudget.missing G).edgeCountIn A+(∑ x∈V,(missed G U x).card)≤budget at few
  have cross : (∑ x∈V,(missed G U x).card)≤budget := by omega
  obtain ⟨size,space,interior,outer,rank⟩ := checked
  change A.length+r=35 at size
  change r≤S.length at space
  have room : r≤V.card := by rwa [sizeV]
  obtain ⟨T,choose⟩ := C46TruncatedShore.prepare (r:=r) (target:=35) G U V separate room minimum cross
    (by simpa only [sizeV] using interior) (by simpa only [sizeU] using outer)
    (fun i=>by simpa only [sizeU,sizeV] using rank i)
  have order : Fintype.card T.Vertices=35 := by rw [T.order,sizeU,size]
  obtain ⟨rim,once,edges⟩ := C35CycleClosure.complete (T.graph G) order choose
  apply absent
  refine ⟨Subtype.val ∘ rim,?_ ,?_⟩
  · intro i j same
    exact once (Subtype.ext same)
  intro i
  have successor : Erdos556.next i=i+1 := by
    apply Fin.ext
    change (i.val+1)%35=(i.val+1)%35
    rfl
  rw [successor]
  exact edges i

#print axioms bound
end Erdos556External.C35LocalPaid
end

-- C35CrossingPaid
section
namespace Erdos556External.C35CrossingPaid
open SimpleGraph RamseyC9 Finset Erdos556External.Even47Numerics
open EvenSeparatorInsertion C46TruncatedShore
open scoped Classical BigOperators
set_option autoImplicit false

def Crossing (a r t d h : Nat) : Prop := a+r=34 ∧ C46ClosureNumbers.Ranked 35 a r t d h

instance (a r t d h : Nat) : Decidable (Crossing a r t d h) := by
  unfold Crossing
  infer_instance

private theorem degree_card {n : Nat} (G : Graph n) (A : Finset (Fin n)) (x : Fin n) :
    G.degreeIn A.toList x=(A.filter (G.Adj x)).card := by
  classical
  unfold Graph.degreeIn
  rw [List.countP_eq_length_filter,←List.toFinset_card_of_nodup (A.nodup_toList.filter _),
    List.toFinset_filter,toList_toFinset]
  simp only [decide_eq_true_eq]

private theorem union_perm {n : Nat} (A S : List (Fin n)) (once : (A++S).Nodup) :
    (A.toFinset∪S.toFinset).toList.Perm (A++S) := by
  apply (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) once).mpr
  intro x
  simp

private theorem path34 {n r : Nat} (G : Graph n) {A S : Finset (Fin n)} (T : Truncation A S r)
    (order : A.card+r=34)
    (closed : ∀ H : SimpleGraph T.Vertices,T.graph G≤H →
      (¬ ∀ x y : T.Vertices,x≠y → H.Adj x y) →
      ∃ x y : T.Vertices,x≠y ∧ ¬H.Adj x y ∧ 35≤H.degree x+H.degree y)
    (a b : T.Vertices) (ne : a≠b) : ∃ P : G.SimplePath 33 a.val b.val,∀ j,P.vertex j∈T.carrier := by
  classical
  have sized : Fintype.card T.Vertices=34 := T.order.trans order
  obtain ⟨W⟩ := HamiltonConnectedClosure.prescribed (T.graph G) (by omega) a b ne (by
    intro H covered incomplete
    obtain ⟨x,y,diff,absent,budget⟩ := closed H covered incomplete
    exact ⟨x,y,diff,absent,by omega⟩)
  let label : Fin 34→Fin n := fun i=>(W.vertex (Fin.cast sized.symm i)).val
  have distinct : Function.Injective label := by
    intro i j eq
    have same := W.vertex.injective (Subtype.ext eq)
    exact Fin.ext (congrArg (fun j : Fin (Fintype.card T.Vertices)=>j.val) same)
  have firstAt : label 0=a.val := congrArg Subtype.val W.starts
  have lastAt : label (Fin.last 33)=b.val := by
    have eq : Fin.cast sized.symm (Fin.last 33)=⟨Fintype.card T.Vertices-1,by omega⟩ := Fin.ext (by simp;omega)
    unfold label
    rw [eq,W.ends]
  have linked (i : Fin 33) : G.Adj (label i.castSucc) (label i.succ) := by
    have room : i.val+1<Fintype.card T.Vertices := by have := i.isLt;omega
    exact W.edge i.val room
  exact ⟨⟨label,distinct,firstAt,lastAt,linked⟩,fun i=>mem_toList.mp (W.vertex (Fin.cast sized.symm i)).property⟩

private theorem join {n r : Nat} (G : Graph n) {A S : Finset (Fin n)} (T : Truncation A S r)
    (order : A.card+r=34)
    (closed : ∀ H : SimpleGraph T.Vertices,T.graph G≤H →
      (¬ ∀ x y : T.Vertices,x≠y → H.Adj x y) →
      ∃ x y : T.Vertices,x≠y ∧ ¬H.Adj x y ∧ 35≤H.degree x+H.degree y)
    (a b x : Fin n) (aT : a∈T.picked) (bT : b∈T.picked) (fresh : x∉T.carrier)
    (ne : a≠b) (xa : G.Adj x a) (xb : G.Adj x b) : ExteriorBlockReduction.ContainsExact G 35 := by
  classical
  let alpha : T.Vertices := ⟨a,mem_toList.mpr (mem_union_right A aT)⟩
  let beta : T.Vertices := ⟨b,mem_toList.mpr (mem_union_right A bT)⟩
  obtain ⟨P,onP⟩ := path34 G T order closed alpha beta (fun eq=>ne (congrArg Subtype.val eq))
  let first := Graph.SimplePath.one (G.symmetric xb)
  have away (i : Fin 2) : first.vertex i≠a := by
    fin_cases i
    · exact ne.symm
    change x≠a
    exact fun eq=>fresh (eq.symm ▸ mem_union_right A aT)
  let Q := first.snoc a away xa
  apply G.cycle_of_two_paths P Q (by decide) (by decide)
  intro i j early before eq
  have cases : j.val=0 ∨ j.val=1 := by omega
  rcases cases with atB|atX
  · have labelB : Q.vertex j=b := by
      have same : j=0 := Fin.ext atB
      subst j
      rfl
    have fixed := P.injective (eq.trans (labelB.trans P.last.symm))
    have value := congrArg (fun k : Fin 34=>k.val) fixed
    change i.val=33 at value
    omega
  have labelX : Q.vertex j=x := by
    have same : j=1 := Fin.ext atX
    subst j
    rfl
  exact fresh ((eq.trans labelX) ▸ onP i)

theorem bound {n : Nat} (G : Graph n) (A S B : List (Fin n))
    (once : (A++S++B).Nodup) (noCross : ∀ x∈A,∀ y∈B,¬G.Adj x y)
    {d r budget capB rawCap goal : Nat}
    (degree : ∀ x∈A,d≤G.degreeIn (A++S++B) x)
    (verified : Crossing A.length r S.length d budget)
    (right : G.edgeCountIn (S++B)≤capB) (raw : G.edgeCountIn B≤rawCap)
    (price : capB+pairs (A++S).length-pairs S.length-(budget+1)≤goal)
    (sparse : pairs (A++S).length+rawCap+B.length*(S.length-r+1)≤goal)
    (avoid : ¬ExteriorBlockReduction.ContainsExact G 35) :
    G.edgeCountIn (A++S++B)≤goal := by
  classical
  by_contra! above
  have below : EvenSeparatorDeficit.deficit G A S≤budget := by
    by_contra! excessive
    exact (not_lt_of_ge ((EvenSeparatorDeficit.bound G A S B once noCross right excessive).trans price)) above
  obtain ⟨onceSides,onceB,sideB⟩ := List.nodup_append.mp once
  obtain ⟨onceA,onceS,sideS⟩ := List.nodup_append.mp onceSides
  let U := A.toFinset
  let V := S.toFinset
  have sizeU : U.card=A.length := List.toFinset_card_of_nodup onceA
  have sizeV : V.card=S.length := List.toFinset_card_of_nodup onceS
  have apart : Disjoint U V := Finset.disjoint_left.mpr (fun x hx hy=>
    sideS x (List.mem_toFinset.mp hx) x (List.mem_toFinset.mp hy) rfl)
  have low (x : Fin n) (hx : x∈U) : d≤G.degreeIn (U∪V).toList x := by
    have inA : x∈A := List.mem_toFinset.mp hx
    have enough := degree x inA
    rw [G.degreeIn_append,CutEdgeBudget.degree_zero G B x (noCross x inA),Nat.add_zero] at enough
    have agree : G.degreeIn (U∪V).toList x=G.degreeIn (A++S) x :=
      (union_perm A S onceSides).countP_eq _
    rwa [agree]
  have missed : (∑ v∈V,(EvenSeparatorInsertion.missed G U v).card)≤budget := by
    change (EdgeDeficitBudget.missing G).edgeCountIn A+(∑ v∈V,(EvenSeparatorInsertion.missed G U v).card)≤budget at below
    omega
  obtain ⟨total,space,big,outer,ranked⟩ := verified
  obtain ⟨T,closed⟩ := prepare (target:=35) (r:=r) (d:=d) (budget:=budget) G U V apart
    (by simpa only [sizeV] using space) low missed
    (by simpa only [sizeV] using big) (by simpa only [sizeU] using outer)
    (fun i=>by simpa only [sizeU,sizeV] using ranked i)
  have exactOrder : U.card+r=34 := by rwa [sizeU]
  have limited (x : Fin n) (onB : x∈B) : (T.picked.filter (G.Adj x)).card≤1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    obtain ⟨aT,xa⟩ := mem_filter.mp ha
    obtain ⟨bT,xb⟩ := mem_filter.mp hb
    by_contra ne
    have fresh : x∉T.carrier := by
      intro carrier
      apply sideB x _ x onB rfl
      rcases mem_union.mp carrier with inA|inT
      · exact List.mem_append_left _ (List.mem_toFinset.mp inA)
      exact List.mem_append_right _ (List.mem_toFinset.mp (T.picked_subset inT))
    exact avoid (join G T exactOrder closed a b x aT bT fresh ne xa xb)
  have row (x : Fin n) (onB : x∈B) : G.degreeIn S x≤S.length-r+1 := by
    let W := V\T.picked
    have split : V=T.picked∪W := by
      ext y
      simp only [W,mem_union,mem_sdiff]
      exact ⟨fun mem=>by by_cases old : y∈T.picked <;> tauto,fun h=>h.elim (fun old=>T.picked_subset old) And.left⟩
    have wCard : W.card=S.length-r := by
      unfold W
      rw [card_sdiff,inter_eq_left.mpr T.picked_subset,T.picked_card,sizeV]
    have transpose : V.toList.Perm S := (List.perm_ext_iff_of_nodup V.nodup_toList onceS).mpr (by simp [V])
    have agree : G.degreeIn S x=G.degreeIn V.toList x := (transpose.countP_eq _).symm
    rw [agree,degree_card]
    have union := card_union_le (T.picked.filter (G.Adj x)) (W.filter (G.Adj x))
    have estimate := card_le_card (filter_subset (G.Adj x) W)
    have localPay := limited x onB
    have subset : V.filter (G.Adj x)⊆T.picked.filter (G.Adj x)∪W.filter (G.Adj x) := by
      intro y selected
      obtain ⟨side,adj⟩ := mem_filter.mp selected
      by_cases onT : y∈T.picked
      · exact mem_union_left _ (mem_filter.mpr ⟨onT,adj⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨side,onT⟩,adj⟩)
    have counted := card_le_card subset
    omega
  have payB := CutEdgeBudget.row_sum_le B (G.degreeIn S) (S.length-r+1) row
  have partition := G.edgeCountIn_append (A++S) B
  rw [CutEdgeBudget.cross_symmetric] at partition
  have sameSum : (B.map (G.degreeIn (A++S))).sum=(B.map (G.degreeIn S)).sum := by
    congr 1
    apply List.map_congr_left
    intro x onB
    have noA : ∀ y∈A,¬G.Adj x y := fun y hy hit=>noCross y hy x onB (G.symmetric hit)
    rw [G.degreeIn_append,CutEdgeBudget.degree_zero G A x noA,Nat.zero_add]
  rw [sameSum] at partition
  have pairCap : G.edgeCountIn (A++S)≤pairs (A++S).length := by
    have exactCount := EdgeDeficitBudget.edges_partition G (A++S) onceSides
    rw [Even47GraphCaps.pairs_eq_choose]
    omega
  omega

#print axioms bound

end Erdos556External.C35CrossingPaid
end

-- C35BridgeNumbers
section
namespace Erdos556External.C35BridgeNumbers
open Even47Numerics
set_option autoImplicit false

inductive Witness (a t b d h : Nat) : Prop where
  | adaptive (lower k : Nat) : C35AdaptiveCut.Ready a t b d h lower k → Witness a t b d h
  | far (lower k : Nat) : C35FarCut.Ready a t b d h lower k → Witness a t b d h
  | near (j c contacts : Nat) : C35NearCut.Ready a t b d h j c contacts → Witness a t b d h
  | pack (tracks : Nat) : C35PackedPaid.Ready a t b d h tracks → Witness a t b d h

def leftCheck (a δ h : Nat) : Bool :=
  (List.range (a/2+1-δ)).all fun i => decide (2*h<(a-1-(δ+i))*(δ+i))

private theorem left_sound {a δ h : Nat} (ok : leftCheck a δ h=true) :
    ∀ z,δ≤z → 2*z≤a → 2*h<(a-1-z)*z := by
  intro z lo hi
  have entry := List.all_eq_true.mp ok (z-δ) (List.mem_range.mpr (by omega))
  rw [show δ+(z-δ)=z by omega] at entry
  exact of_decide_eq_true entry

def adaptiveCheck (a t b d h lower k : Nat) : Bool :=
  decide (4<t ∧ 3≤a ∧ b<6*(d-t) ∧ 2≤d-t ∧
    (lower=1 ∨ (lower=2 ∧ h+2≤a ∧ k=6)) ∧ 4≤k ∧ b<k*((d-t)+1) ∧
    a+C35AdaptiveCut.reach k≤32 ∧ 32-a-lower+2≤t) &&
  leftCheck a (d-t) h &&
  (List.range (32-a-lower)).all fun j => decide (2*(h/(t-2-(32-a-lower)+j+1))+j<a-1)

private theorem adaptive_sound {a t b d h lower k : Nat}
    (ok : adaptiveCheck a t b d h lower k=true) : Witness a t b d h := by
  obtain ⟨firstParts,ranks⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨numbers,left⟩ := Bool.and_eq_true_iff.mp firstParts
  obtain ⟨few,asize,bsize,degree,mode,more,short,roomA,roomT⟩ :
      4<t ∧ 3≤a ∧ b<6*(d-t) ∧ 2≤d-t ∧ (lower=1 ∨ (lower=2 ∧ h+2≤a ∧ k=6)) ∧ 4≤k ∧
        b<k*((d-t)+1) ∧ a+C35AdaptiveCut.reach k≤32 ∧ 32-a-lower+2≤t := of_decide_eq_true numbers
  refine .adaptive lower k ⟨few,asize,bsize,degree,mode,more,short,roomA,roomT,left_sound left,?_⟩
  intro i hi
  exact of_decide_eq_true (List.all_eq_true.mp ranks i (List.mem_range.mpr hi))

private def exceptional (a t b d h : Nat) : Prop :=
  (a,t,b,d,h) ∈ [(15,17,49,26,4),
    (16,17,49,25,12),
    (17,17,49,25,21),
    (18,16,51,27,20),
    (18,17,50,27,38),
    (19,17,49,27,40),
    (20,16,51,26,40),
    (25,13,33,26,65),
    (23,15,33,26,65),
    (25,14,33,26,78),
    (24,15,34,26,68),
    (23,16,35,25,62),
    (22,17,37,25,55),
    (22,17,38,25,52),
    (17,17,48,25,13),
    (18,17,48,25,23),
    (19,17,47,25,27),
    (19,17,48,25,34),
    (20,17,47,25,39),
    (21,17,46,25,46),
    (22,17,45,25,55),
    (21,17,47,27,50),
    (22,17,46,27,58),
    (20,16,50,25,32),
    (17,17,52,25,6),
    (22,16,50,26,55),
    (23,16,49,26,61),
    (17,17,54,26,6),
    (17,17,55,26,6),
    (21,17,51,26,48),
    (17,17,56,26,6),
    (21,17,52,26,48),
    (24,15,52,26,66),
    (17,17,57,26,5),
    (21,17,53,26,48),
    (16,18,57,26,12),
    (17,18,56,26,22),
    (22,17,53,27,60),
    (22,17,54,27,59),
    (22,17,55,27,58),
    (22,17,56,27,57),
    (23,17,57,28,66),
    (23,17,58,28,63),
    (17,19,68,29,6),
    (21,19,64,29,57),
    (16,20,68,29,12),
    (17,20,67,29,23),
    (17,20,71,30,7),
    (17,20,72,30,4),
    (16,21,72,30,10),
    (17,21,71,30,21),
    (17,21,75,31,6),
    (17,21,76,31,3),
    (16,22,76,31,9),
    (17,22,75,31,20),
    (17,22,79,32,6),
    (17,22,80,32,3),
    (16,23,80,32,9),
    (17,23,79,32,20),
    (17,23,83,33,6),
    (17,23,84,33,3),
    (16,24,84,33,9),
    (17,24,83,33,20),
    (17,24,87,34,6),
    (14,17,50,26,6),
    (15,17,50,25,13),
    (16,17,50,25,21),
    (17,17,50,25,30),
    (15,18,58,26,3),
    (15,20,69,29,2),
    (15,21,73,30,0)]

private instance (a t b d h : Nat) : Decidable (exceptional a t b d h) := by
  unfold exceptional
  infer_instance

private theorem exceptional_sound {a t b d h : Nat} (selected : exceptional a t b d h) :
    Witness a t b d h := by
  simp only [exceptional,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at selected
  rcases selected with ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩
  · exact .far 3 5 C35FarCutCells.order81_1
  · exact .far 2 6 C35FarCutCells.order82_2
  · exact .far 2 6 C35FarCutCells.order83_3
  · exact .far 2 5 C35FarCutCells.order85_4
  · exact .far 3 5 C35FarCutCells.order85_5
  · exact .far 2 5 C35FarCutCells.order85_6
  · exact .far 2 5 C35FarCutCells.order87_7
  · exact .near 65 0 6 C35NearCutCells.order71_1
  · exact .near 60 4 6 C35NearCutCells.order71_2
  · exact .near 71 6 6 C35NearCutCells.order72_3
  · exact .near 65 2 6 C35NearCutCells.order73_4
  · exact .near 58 3 6 C35NearCutCells.order74_5
  · exact .near 51 3 6 C35NearCutCells.order76_6
  · exact .near 51 0 6 C35NearCutCells.order77_7
  · exact .near 13 0 6 C35NearCutCells.order82_8
  · exact .near 23 0 6 C35NearCutCells.order83_9
  · exact .near 27 0 6 C35NearCutCells.order83_10
  · exact .near 34 0 6 C35NearCutCells.order84_11
  · exact .near 39 0 6 C35NearCutCells.order84_12
  · exact .near 46 0 6 C35NearCutCells.order84_13
  · exact .near 51 3 6 C35NearCutCells.order84_14
  · exact .near 49 0 6 C35NearCutCells.order85_15
  · exact .near 54 3 6 C35NearCutCells.order85_16
  · exact .near 32 0 6 C35NearCutCells.order86_17
  · exact .near 6 0 6 C35NearCutCells.order86_18
  · exact .near 54 0 6 C35NearCutCells.order88_19
  · exact .near 59 1 6 C35NearCutCells.order88_20
  · exact .near 6 0 6 C35NearCutCells.order88_21
  · exact .near 6 0 6 C35NearCutCells.order89_22
  · exact .near 48 0 6 C35NearCutCells.order89_23
  · exact .near 6 0 6 C35NearCutCells.order90_24
  · exact .near 48 0 6 C35NearCutCells.order90_25
  · exact .near 65 0 6 C35NearCutCells.order91_26
  · exact .near 5 0 6 C35NearCutCells.order91_27
  · exact .near 48 0 6 C35NearCutCells.order91_28
  · exact .near 12 0 7 C35NearCutCells.order91_29
  · exact .near 22 0 7 C35NearCutCells.order91_30
  · exact .near 54 5 6 C35NearCutCells.order92_31
  · exact .near 54 4 6 C35NearCutCells.order93_32
  · exact .near 54 3 6 C35NearCutCells.order94_33
  · exact .near 54 2 6 C35NearCutCells.order95_34
  · exact .near 60 5 6 C35NearCutCells.order97_35
  · exact .near 60 2 6 C35NearCutCells.order98_36
  · exact .near 6 0 7 C35NearCutCells.order104_37
  · exact .near 49 7 6 C35NearCutCells.order104_38
  · exact .near 12 0 7 C35NearCutCells.order104_39
  · exact .near 23 0 7 C35NearCutCells.order104_40
  · exact .near 7 0 7 C35NearCutCells.order108_41
  · exact .near 4 0 7 C35NearCutCells.order109_42
  · exact .near 10 0 8 C35NearCutCells.order109_43
  · exact .near 21 0 8 C35NearCutCells.order109_44
  · exact .near 6 0 7 C35NearCutCells.order113_45
  · exact .near 3 0 7 C35NearCutCells.order114_46
  · exact .near 9 0 8 C35NearCutCells.order114_47
  · exact .near 20 0 8 C35NearCutCells.order114_48
  · exact .near 6 0 8 C35NearCutCells.order118_49
  · exact .near 3 0 8 C35NearCutCells.order119_50
  · exact .near 9 0 9 C35NearCutCells.order119_51
  · exact .near 20 0 8 C35NearCutCells.order119_52
  · exact .near 6 0 8 C35NearCutCells.order123_53
  · exact .near 3 0 8 C35NearCutCells.order124_54
  · exact .near 9 0 9 C35NearCutCells.order124_55
  · exact .near 20 0 9 C35NearCutCells.order124_56
  · exact .near 6 0 8 C35NearCutCells.order128_57
  · exact .pack 5 C35PackedCells.order81_1
  · exact .pack 3 C35PackedCells.order82_2
  · exact .pack 4 C35PackedCells.order83_3
  · exact .pack 4 C35PackedCells.order84_4
  · exact .pack 4 C35PackedCells.order91_5
  · exact .pack 5 C35PackedCells.order104_6
  exact .pack 5 C35PackedCells.order109_7

def check (a t b d h : Nat) : Bool :=
  adaptiveCheck a t b d h 1 6 || adaptiveCheck a t b d h 2 6 ||
  adaptiveCheck a t b d h 1 5 || adaptiveCheck a t b d h 1 4 || decide (exceptional a t b d h)

private theorem check_sound {a t b d h : Nat} (ok : check a t b d h=true) : Witness a t b d h := by
  unfold check at ok
  rcases Bool.or_eq_true_iff.mp ok with regular | special
  · rcases Bool.or_eq_true_iff.mp regular with regular | fourth
    · rcases Bool.or_eq_true_iff.mp regular with regular | third
      · rcases Bool.or_eq_true_iff.mp regular with first | second
        · exact adaptive_sound first
        exact adaptive_sound second
      exact adaptive_sound third
    exact adaptive_sound fourth
  exact exceptional_sound (of_decide_eq_true special)

def Local (a t d h : Nat) : Prop := C46ClosureNumbers.Numeric 35 (a-t) (35-(a-t)) t d h

def Crossing (f : Nat → Nat) (s d t a b h : Nat) : Prop :=
  C35CrossingPaid.Crossing (a-t) (34-(a-t)) t d h ∧
    pairs a+f (b-t)+(b-t)*(t-(34-(a-t))+1)≤f s

instance (a t d h : Nat) : Decidable (Local a t d h) := by
  unfold Local
  infer_instance

instance (f : Nat → Nat) (s d t a b h : Nat) : Decidable (Crossing f s d t a b h) := by
  unfold Crossing
  infer_instance

def Side (f : Nat → Nat) (s d t a b : Nat) : Prop :=
  ∃ h, f b+pairs a-pairs t-(h+1)≤f s ∧
    (Witness (a-t) t (b-t) d h ∨ Local a t d h ∨ Crossing f s d t a b h)

def Paid (f : Nat → Nat) (s d t a b : Nat) : Prop :=
  C51HamiltonPaidDispatch.Paid 35 f s d t a b ∨ Side f s d t a b ∨ Side f s d t b a

def sideCheck (f : Nat → Nat) (s d t a b : Nat) : Bool :=
  let h := f b+pairs a-pairs t-(f s+1)
  decide (f b+pairs a-pairs t-(h+1)≤f s) &&
    (check (a-t) t (b-t) d h || (decide (Local a t d h) || decide (Crossing f s d t a b h)))

def reflects (f : Nat → Nat) (s d t a b : Nat) : Bool :=
  C51HamiltonPaidDispatch.reflects 35 f s d t a b || (sideCheck f s d t a b || sideCheck f s d t b a)

private theorem side_sound {f : Nat → Nat} {s d t a b : Nat}
    (ok : sideCheck f s d t a b=true) : Side f s d t a b := by
  obtain ⟨cost,choice⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨_,of_decide_eq_true cost,?_⟩
  rcases Bool.or_eq_true_iff.mp choice with route | shore
  · exact Or.inl (check_sound route)
  rcases Bool.or_eq_true_iff.mp shore with localCheck | crossing
  · exact Or.inr (Or.inl (of_decide_eq_true localCheck))
  exact Or.inr (Or.inr (of_decide_eq_true crossing))

theorem sound {f : Nat → Nat} {s d t a b : Nat}
    (ok : reflects f s d t a b=true) : Paid f s d t a b := by
  rcases Bool.or_eq_true_iff.mp ok with standard | bridge
  · exact Or.inl (C51HamiltonPaidDispatch.sound standard)
  rcases Bool.or_eq_true_iff.mp bridge with left | right
  · exact Or.inr (Or.inl (side_sound left))
  exact Or.inr (Or.inr (side_sound right))

#print axioms sound
end Erdos556External.C35BridgeNumbers
end

-- C35RankedProfileChecks
section
namespace Erdos556External.C35RankedProfileChecks

open C35RankedProfileData
set_option autoImplicit false

def width (s t : Nat) : Nat := (s+t)/2+1-(degree s+1)

def plainRow (s t : Nat) : Bool :=
  (List.range (width s t)).all fun j =>
    let a := degree s+1+j
    decide (ceiling a + ceiling (s+t-a)≤ceiling s)

def row (s t : Nat) : Bool :=
  (List.range (width s t)).all fun j =>
    let a := degree s+1+j
    C35BridgeNumbers.reflects ceiling s (degree s) t a (s+t-a)

def verified (s : Nat) : Bool :=
  plainRow s (plainThrough s) &&
    (List.range (links s - (plainThrough s+1))).all fun i => row s (plainThrough s+1+i)

end Erdos556External.C35RankedProfileChecks
end
