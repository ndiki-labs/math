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

-- C33RankedProfileData
section
/-! Numeric data of the final candidate C43 ramp. -/
namespace Erdos556External.C33RankedProfileData

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def caps : Array Nat := #[0, 0, 1, 3, 6, 10, 15, 21, 28, 36, 45, 55,
  66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253,
  276, 300, 325, 351, 378, 406, 435, 465, 496, 497, 499, 502,
  506, 511, 517, 524, 532, 541, 551, 562, 574, 587, 601, 616,
  632, 649, 667, 686, 706, 727, 749, 772, 796, 821, 847, 874,
  902, 931, 961, 992, 993, 1017, 1040, 1064, 1088, 1112, 1136, 1159,
  1182, 1206, 1231, 1256, 1281, 1306, 1329, 1354, 1377, 1400, 1423, 1446,
  1469, 1492, 1515, 1538, 1562, 1586, 1610, 1635, 1659, 1684, 1709, 1734,
  1759, 1785, 1811, 1837, 1863, 1890, 1918, 1946, 1975, 2004, 2033, 2062,
  2091, 2120, 2150, 2180, 2210, 2240, 2270, 2301, 2332, 2363, 2394, 2425,
  2457, 2489, 2521, 2553, 2585, 2618, 2651, 2684, 2717, 2751]
private def degrees : Array Nat := #[25, 24, 25, 25, 25, 25, 24, 24, 25, 26, 26, 26,
  26, 24, 26, 24, 24, 24, 24, 24, 24, 24, 24, 25,
  25, 25, 26, 25, 26, 26, 26, 26, 27, 27, 27, 27,
  28, 29, 29, 30, 30, 30, 30, 30, 30, 31, 31, 31,
  31, 31, 32, 32, 32, 32, 32, 33, 33, 33, 33, 33,
  34, 34, 34, 34, 35]
private def linksData : Array Nat := #[15, 16, 15, 15, 15, 16, 18, 18, 17, 16, 16, 16,
  17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18,
  18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18,
  18, 18, 18, 18, 18, 18, 18, 21, 22, 18, 18, 21,
  22, 23, 18, 21, 22, 23, 24, 21, 22, 23, 24, 25,
  22, 23, 24, 25, 22]
private def plainData : Array Nat := #[5, 7, 8, 9, 10, 10, 10, 11, 11, 11, 11, 11,
  11, 11, 11, 11, 11, 10, 10, 10, 11, 11, 11, 11,
  11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
  11, 11, 12, 12, 12, 12, 13, 13, 13, 13, 14, 14,
  14, 14, 15, 15, 16, 16, 16, 17, 17, 17, 17, 17,
  18, 18, 19, 19, 20]

def ceiling (s : Nat) : Nat := caps[s]?.getD 0
def degree (s : Nat) : Nat := degrees[s-65]?.getD 0
def links (s : Nat) : Nat := linksData[s-65]?.getD 0
def plainThrough (s : Nat) : Nat := plainData[s-65]?.getD 0

theorem terminal : ceiling 129=2751 := by decide +kernel

private theorem monotoneStep (s : Fin 129) : ceiling s.val≤ceiling (s.val+1) := by
  have full : ∀ i : Fin 129, ceiling i.val≤ceiling (i.val+1) := by decide +kernel
  exact full s

theorem monotone {a b : Nat} (ordered : a≤b) (top : b≤129) : ceiling a≤ceiling b := by
  induction b with
  | zero => rw [show a=0 by omega]
  | succ b ih =>
    by_cases last : a=b+1
    · rw [last]
    exact (ih (by omega) (by omega)).trans (monotoneStep ⟨b,by omega⟩)

theorem rowSizes {s : Nat} (late : 65≤s) (top : s≤129) :
    links s≤s ∧ plainThrough s<links s ∧ links s≤degree s+1 := by
  have full : ∀ i : Fin 130,65 ≤ i.val →
      links i.val ≤ i.val ∧ plainThrough i.val<links i.val ∧ links i.val ≤ degree i.val+1 := by
    decide +kernel
  exact full ⟨s,by omega⟩ late

#print axioms terminal
#print axioms monotone
#print axioms rowSizes
end Erdos556External.C33RankedProfileData
end

-- C33AdaptiveCut
section
/-! A whole cut can be paid by joining a short component path to a ranked
Hamiltonian path in the other shore. -/
namespace Erdos556External.C33AdaptiveCut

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
  pathRoom : a+reach k≤30
  cutRoom : 30-a-lower+2≤t
  hamilton : ∀ z,d-t≤z → 2*z≤a → 2*h<(a-1-z)*z
  ranks : ∀ j,j<30-a-lower → 2*(h/(t-2-(30-a-lower)+j+1))+j<a-1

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
    ExteriorBlockReduction.ContainsExact ambient 33 := by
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
  let r := 30-A.length-q
  have rLeast : r≤30-A.length-lower := by dsimp [r];omega
  have enoughA : 3≤L.card := by rw [lSize];exact ready.leftSize
  have enoughT : r+2≤T.card := by rw [tSize];exact (Nat.add_le_add_right rLeast 2).trans ready.cutRoom
  have hamilton (z : Nat) (lo : δ≤z) (hi : 2*z≤L.card) :
      2*(EdgeDeficitBudget.missing ambient).edgeCountIn L.toList<(L.card-1-z)*z := by
    rw [lSize] at hi ⊢
    exact (Nat.mul_le_mul_left 2 smallMissing).trans_lt (ready.hamilton z lo hi)
  have room (i : Nat) (hi : i<r) : 2*(h/(T.card-2-r+i+1))+i<L.card-1 := by
    rw [lSize,tSize]
    have budget := ready.ranks i (hi.trans_le rLeast)
    have smaller : S.length-2-(30-A.length-lower)+i+1≤S.length-2-r+i+1 := by omega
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
  have length : L.card+r+1+(q+2)=33 := by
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
    (avoid : ¬ExteriorBlockReduction.ContainsExact ambient 33)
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
end Erdos556External.C33AdaptiveCut
end

-- C33FarCut
section
/-! A whole cut can be paid by joining a short component path to a ranked
Hamiltonian path in the other shore. -/
namespace Erdos556External.C33FarCut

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
  pathRoom : a+reach k≤30
  cutRoom : 30-a-lower+2≤t
  hamilton : ∀ z,d-t≤z → 2*z≤a → 2*h<(a-1-z)*z
  ranks : ∀ j,j<30-a-lower → 2*(h/(t-2-(30-a-lower)+j+1))+j<a-1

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
    ExteriorBlockReduction.ContainsExact ambient 33 := by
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
  let r := 30-A.length-q
  have rLeast : r≤30-A.length-lower := by dsimp [r];omega
  have enoughA : 3≤L.card := by rw [lSize];exact ready.leftSize
  have enoughT : r+2≤T.card := by rw [tSize];exact (Nat.add_le_add_right rLeast 2).trans ready.cutRoom
  have hamilton (z : Nat) (lo : δ≤z) (hi : 2*z≤L.card) :
      2*(EdgeDeficitBudget.missing ambient).edgeCountIn L.toList<(L.card-1-z)*z := by
    rw [lSize] at hi ⊢
    exact (Nat.mul_le_mul_left 2 smallMissing).trans_lt (ready.hamilton z lo hi)
  have room (i : Nat) (hi : i<r) : 2*(h/(T.card-2-r+i+1))+i<L.card-1 := by
    rw [lSize,tSize]
    have budget := ready.ranks i (hi.trans_le rLeast)
    have smaller : S.length-2-(30-A.length-lower)+i+1≤S.length-2-r+i+1 := by omega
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
  have length : L.card+r+1+(q+2)=33 := by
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
    (avoid : ¬ExteriorBlockReduction.ContainsExact ambient 33)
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
end Erdos556External.C33FarCut
end

-- C33FarCutCells
section
namespace Erdos556External.C33FarCutCells
set_option autoImplicit false

private theorem ready {a t b d h lower k : Nat}
    (sizes : 3≤a ∧ (k=5 ∨ k=6) ∧ b<k*((d-t)+1) ∧ 2≤d-t)
    (mode : (lower=2 ∧ 4+h/(a-1)<t) ∨
      (lower=3 ∧ 12+h/(a-1)<t ∧ 6≤d-t ∧ b<6*(d-t)))
    (room : a+C33FarCut.reach k≤30 ∧ 30-a-lower+2≤t)
    (hamilton : ∀ z : Fin (a/2+1),d-t≤z.val → 2*h<(a-1-z.val)*z.val)
    (rank : ∀ j : Fin (30-a-lower),2*(h/(t-2-(30-a-lower)+j.val+1))+j.val<a-1) :
    C33FarCut.Ready a t b d h lower k := by
  refine ⟨sizes.1,sizes.2.1,sizes.2.2.1,sizes.2.2.2,mode,room.1,room.2,?_,?_⟩
  · intro z lower upper
    exact hamilton ⟨z,by omega⟩ lower
  intro j hj
  exact rank ⟨j,hj⟩

theorem order77_1 : C33FarCut.Ready 14 16 47 26 0 3 5 :=
  ready (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

#print axioms order77_1

theorem order79_2 : C33FarCut.Ready 16 17 46 26 29 2 5 :=
  ready (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

#print axioms order79_2

theorem order91_3 : C33FarCut.Ready 15 17 59 26 5 2 6 :=
  ready (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

#print axioms order91_3

end Erdos556External.C33FarCutCells
end

-- C33NearCut
section
/-! Use either the internal missing-edge budget or the complementary cross budget. -/
namespace Erdos556External.C33NearCut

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
  pathRoom : a+2≤30
  cutRoom : 30-a-1+2+c≤t
  hamilton : ∀ z,d-t≤z → 2*z≤a → 2*j<(a-1-z)*z
  ranks : ∀ i,i<30-a-1 → 2*(h/(t-2-(30-a-1)+i+1))+i<a-1
  splitBudget : h≤j+c+1
  cross : a+3≤d-t+(a-c)
  bulk : ∀ q,1≤q → q≤2 → a+(30-a-q)+3≤2*(d-t+(30-a-q)+2)
  outer : (a+(30-a-1)+3≤2*a ∨ h≤j)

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
    ExteriorBlockReduction.ContainsExact ambient 33 := by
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
  let r := 30-A.length-q
  have rLeast : r≤30-A.length-1 := by dsimp [r];omega
  have enoughA : 3≤L.card := by rw [lSize];exact ready.leftSize
  have enoughT : r+2+c≤T.card := by rw [tSize];have limit := ready.cutRoom;omega
  have room (i : Nat) (hi : i<r) : 2*(h/(T.card-2-r+i+1))+i<L.card-1 := by
    rw [lSize,tSize]
    have budget := ready.ranks i (hi.trans_le rLeast)
    have smaller : S.length-2-(30-A.length-1)+i+1≤S.length-2-r+i+1 := by omega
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
  have length : L.card+r+1+(q+2)=33 := by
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
    (avoid : ¬ExteriorBlockReduction.ContainsExact ambient 33)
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
end Erdos556External.C33NearCut
end

-- C33NearCutCells
section
namespace Erdos556External.C33NearCutCells
set_option autoImplicit false

private theorem ready {a t b d h j c contacts : Nat}
    (size : 3≤a ∧ b<contacts*((d-t)+1) ∧ 5≤d-t ∧ contacts≤d-t+1)
    (room : 2*(contacts-1)+h/(a-1)<t ∧ a+2≤30 ∧ 30-a-1+2+c≤t)
    (hamilton : ∀ z : Fin (a/2+1),d-t≤z.val → 2*j<(a-1-z.val)*z.val)
    (rank : ∀ i : Fin (30-a-1),2*(h/(t-2-(30-a-1)+i.val+1))+i.val<a-1)
    (budgets : h≤j+c+1 ∧ a+3≤d-t+(a-c) ∧ (a+(30-a-1)+3≤2*a ∨ h≤j))
    (bulk : ∀ q : Fin 3,1≤q.val → a+(30-a-q.val)+3≤2*(d-t+(30-a-q.val)+2)) :
    C33NearCut.Ready a t b d h j c contacts := by
  refine ⟨size.1,size.2.1,size.2.2.1,size.2.2.2,room.1,room.2.1,room.2.2,?_,?_,budgets.1,budgets.2.1,?_,budgets.2.2⟩
  · intro z lo hi
    exact hamilton ⟨z,by omega⟩ lo
  · intro i hi
    exact rank ⟨i,hi⟩
  intro q lo hi
  exact bulk ⟨q,by omega⟩ lo

theorem order67_1 : C33NearCut.Ready 23 13 31 25 61 61 0 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order67_1

theorem order70_2 : C33NearCut.Ready 22 15 33 25 56 54 1 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order70_2

theorem order71_3 : C33NearCut.Ready 21 16 34 24 53 47 5 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order71_3

theorem order71_4 : C33NearCut.Ready 19 17 35 24 40 38 1 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order71_4

theorem order72_5 : C33NearCut.Ready 21 16 35 24 49 47 1 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order72_5

theorem order78_6 : C33NearCut.Ready 16 17 45 24 23 23 0 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order78_6

theorem order78_7 : C33NearCut.Ready 17 17 44 24 26 26 0 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order78_7

theorem order78_8 : C33NearCut.Ready 18 17 43 24 31 31 0 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order78_8

theorem order79_9 : C33NearCut.Ready 19 17 43 26 41 40 0 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order79_9

theorem order79_10 : C33NearCut.Ready 20 17 42 26 49 44 4 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order79_10

theorem order80_11 : C33NearCut.Ready 17 16 47 24 22 22 0 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order80_11

theorem order80_12 : C33NearCut.Ready 16 17 47 24 7 7 0 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order80_12

theorem order81_13 : C33NearCut.Ready 18 16 47 24 32 32 0 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order81_13

theorem order81_14 : C33NearCut.Ready 19 16 46 24 35 35 0 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order81_14

theorem order81_15 : C33NearCut.Ready 16 17 48 24 8 8 0 7 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order81_15

theorem order81_16 : C33NearCut.Ready 17 17 47 24 17 17 0 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order81_16

theorem order82_17 : C33NearCut.Ready 19 16 47 24 43 39 3 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order82_17

theorem order82_18 : C33NearCut.Ready 20 16 46 24 47 43 3 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order82_18

theorem order82_19 : C33NearCut.Ready 21 16 45 24 53 47 5 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order82_19

theorem order82_20 : C33NearCut.Ready 15 17 50 24 0 0 0 7 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order82_20

theorem order82_21 : C33NearCut.Ready 16 17 49 24 8 8 0 7 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order82_21

theorem order83_22 : C33NearCut.Ready 15 17 51 24 1 1 0 7 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order83_22

theorem order83_23 : C33NearCut.Ready 16 17 50 24 9 9 0 7 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order83_23

theorem order83_24 : C33NearCut.Ready 19 17 47 24 40 38 1 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order83_24

theorem order84_25 : C33NearCut.Ready 21 15 48 24 47 47 0 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order84_25

theorem order84_26 : C33NearCut.Ready 15 17 52 24 2 2 0 7 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order84_26

theorem order84_27 : C33NearCut.Ready 16 17 51 24 10 10 0 7 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order84_27

theorem order85_28 : C33NearCut.Ready 22 15 48 24 60 53 6 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order85_28

theorem order85_29 : C33NearCut.Ready 15 17 53 24 3 3 0 7 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order85_29

theorem order85_30 : C33NearCut.Ready 16 17 52 24 11 11 0 7 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order85_30

theorem order86_31 : C33NearCut.Ready 15 17 54 24 3 3 0 7 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order86_31

theorem order86_32 : C33NearCut.Ready 16 17 53 24 12 12 0 7 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order86_32

theorem order87_33 : C33NearCut.Ready 15 17 55 24 3 3 0 7 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order87_33

theorem order87_34 : C33NearCut.Ready 16 17 54 24 12 12 0 7 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order87_34

theorem order88_35 : C33NearCut.Ready 15 17 56 25 3 3 0 7 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order88_35

theorem order88_36 : C33NearCut.Ready 16 17 55 25 11 11 0 7 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order88_36

theorem order88_37 : C33NearCut.Ready 19 17 52 25 43 39 3 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order88_37

theorem order89_38 : C33NearCut.Ready 15 17 57 25 4 4 0 7 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order89_38

theorem order89_39 : C33NearCut.Ready 16 17 56 25 11 11 0 7 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order89_39

theorem order89_40 : C33NearCut.Ready 19 17 53 25 43 39 3 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order89_40

theorem order90_41 : C33NearCut.Ready 15 17 58 25 5 5 0 7 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order90_41

theorem order90_42 : C33NearCut.Ready 16 17 57 25 12 12 0 7 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order90_42

theorem order91_43 : C33NearCut.Ready 16 17 58 26 12 12 0 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order91_43

theorem order91_44 : C33NearCut.Ready 17 17 57 26 20 20 0 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order91_44

theorem order92_45 : C33NearCut.Ready 15 17 60 25 6 6 0 7 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order92_45

theorem order92_46 : C33NearCut.Ready 16 17 59 25 13 13 0 7 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order92_46

theorem order93_47 : C33NearCut.Ready 15 17 61 26 4 4 0 7 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order93_47

theorem order93_48 : C33NearCut.Ready 16 17 60 26 13 13 0 7 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order93_48

theorem order93_49 : C33NearCut.Ready 17 17 59 26 21 21 0 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order93_49

theorem order93_50 : C33NearCut.Ready 20 17 56 26 51 44 6 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order93_50

theorem order94_51 : C33NearCut.Ready 15 17 62 26 4 4 0 7 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order94_51

theorem order94_52 : C33NearCut.Ready 16 17 61 26 11 11 0 7 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order94_52

theorem order94_53 : C33NearCut.Ready 20 17 57 26 51 44 6 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order94_53

theorem order95_54 : C33NearCut.Ready 15 17 63 26 2 2 0 7 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order95_54

theorem order95_55 : C33NearCut.Ready 16 17 62 26 11 11 0 7 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order95_55

theorem order95_56 : C33NearCut.Ready 20 17 58 26 51 44 6 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order95_56

theorem order96_57 : C33NearCut.Ready 15 17 64 26 0 0 0 7 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order96_57

theorem order96_58 : C33NearCut.Ready 16 17 63 26 9 9 0 7 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order96_58

theorem order96_59 : C33NearCut.Ready 20 17 59 26 51 44 6 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order96_59

theorem order97_60 : C33NearCut.Ready 16 17 64 27 6 6 0 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order97_60

theorem order97_61 : C33NearCut.Ready 20 17 60 27 50 44 5 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order97_61

theorem order98_62 : C33NearCut.Ready 16 17 65 27 3 3 0 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order98_62

theorem order98_63 : C33NearCut.Ready 20 17 61 27 47 44 2 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order98_63

theorem order99_64 : C33NearCut.Ready 16 17 66 27 0 0 0 7 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order99_64

theorem order99_65 : C33NearCut.Ready 20 17 62 27 46 44 1 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order99_65

theorem order100_66 : C33NearCut.Ready 21 17 62 27 57 49 7 6 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order100_66

theorem order108_67 : C33NearCut.Ready 16 20 72 30 7 7 0 7 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order108_67

theorem order109_68 : C33NearCut.Ready 16 20 73 30 3 3 0 7 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order109_68

theorem order109_69 : C33NearCut.Ready 15 21 73 30 8 8 0 8 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order109_69

theorem order109_70 : C33NearCut.Ready 16 21 72 30 19 19 0 8 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order109_70

theorem order113_71 : C33NearCut.Ready 16 21 76 31 0 0 0 7 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order113_71

theorem order114_72 : C33NearCut.Ready 15 22 77 31 1 1 0 8 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order114_72

theorem order114_73 : C33NearCut.Ready 16 22 76 31 12 12 0 8 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order114_73

theorem order119_74 : C33NearCut.Ready 16 23 80 32 8 8 0 9 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order119_74

theorem order124_75 : C33NearCut.Ready 16 24 84 33 9 9 0 9 :=
  ready (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms order124_75

end Erdos556External.C33NearCutCells
end

-- C33PackedPaid
section
/-! A whole cut can be paid by joining a short component path to a ranked
Hamiltonian path in the other shore. -/
namespace Erdos556External.C33PackedPaid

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
  pathRoom : a+reach tracks b≤30
  cutRoom : 30-a-tracks+2≤t
  hamilton : ∀ z,d-t≤z → 2*z≤a → 2*h<(a-1-z)*z
  ranks : ∀ j,j<30-a-tracks → 2*(h/(t-2-(30-a-tracks)+j+1))+j<a-1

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
    ExteriorBlockReduction.ContainsExact ambient 33 := by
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
  let r := 30-A.length-q
  have rLeast : r≤30-A.length-tracks := by dsimp [r];omega
  have enoughA : 3≤L.card := by rw [lSize];exact ready.leftSize
  have enoughT : r+2≤T.card := by rw [tSize];exact (Nat.add_le_add_right rLeast 2).trans ready.cutRoom
  have hamilton (z : Nat) (lo : δ≤z) (hi : 2*z≤L.card) :
      2*(EdgeDeficitBudget.missing ambient).edgeCountIn L.toList<(L.card-1-z)*z := by
    rw [lSize] at hi ⊢
    exact (Nat.mul_le_mul_left 2 smallMissing).trans_lt (ready.hamilton z lo hi)
  have room (i : Nat) (hi : i<r) : 2*(h/(T.card-2-r+i+1))+i<L.card-1 := by
    rw [lSize,tSize]
    have budget := ready.ranks i (hi.trans_le rLeast)
    have smaller : S.length-2-(30-A.length-tracks)+i+1≤S.length-2-r+i+1 := by omega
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
  have length : L.card+r+1+(q+2)=33 := by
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
    (avoid : ¬ExteriorBlockReduction.ContainsExact ambient 33)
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
end Erdos556External.C33PackedPaid
end

-- C33PackedCells
section
namespace Erdos556External.C33PackedCells
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

private theorem ready {a t b d h tracks : Nat}
    (bounds : 3≤a ∧ 0<tracks ∧ tracks+tracks≤d-t+1 ∧ tracks+tracks+h/(a-1)≤t ∧
      a+C33PackedPaid.reach tracks b≤30 ∧ 30-a-tracks+2≤t)
    (hamilton : ∀ z : Fin (a/2+1),d-t≤z.val → 2*h<(a-1-z.val)*z.val)
    (rank : ∀ j : Fin (30-a-tracks),2*(h/(t-2-(30-a-tracks)+j.val+1))+j.val<a-1) :
    C33PackedPaid.Ready a t b d h tracks := by
  obtain ⟨left,positive,stock,ports,length,space⟩ := bounds
  refine ⟨left,positive,stock,ports,length,space,?_,?_⟩
  · intro z lo hi
    exact hamilton ⟨z,by omega⟩ lo
  intro j hj
  exact rank ⟨j,hj⟩

theorem order65_1 : C33PackedPaid.Ready 21 14 30 25 60 4 :=
  ready (by decide +kernel) (by decide +kernel) (by decide +kernel)

#print axioms order65_1

theorem order78_2 : C33PackedPaid.Ready 15 17 46 24 22 4 :=
  ready (by decide +kernel) (by decide +kernel) (by decide +kernel)

#print axioms order78_2

end Erdos556External.C33PackedCells
end

-- C33CycleClosure
section
namespace Erdos556External.C33CycleClosure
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
  ∃ rim : Fin 33 → V, Function.Injective rim ∧ ∀ i,G.Adj (rim i) (rim (i+1))

private theorem pull {V : Type u} [Fintype V] (G : SimpleGraph V)
    (size : Fintype.card V=33) {u v : V} (distinct : u≠v)
    (density : 33≤G.degree u+G.degree v)
    (cycle : CycleOrder ((closureOreFact% Erdos556External.HamiltonConnectedOre.addLink) G distinct)) :
    CycleOrder G := by
  classical
  obtain ⟨rim,once,edge⟩ := cycle
  by_cases ready : ∀ i : Fin 33,G.Adj (rim i) (rim (i+1))
  · exact ⟨rim,once,ready⟩
  push Not at ready
  obtain ⟨gap,missing⟩ := ready
  have endpoints (i : Fin 33) (absent : ¬G.Adj (rim i) (rim (i+1))) :
      (rim i=u ∧ rim (i+1)=v) ∨ (rim i=v ∧ rim (i+1)=u) := by
    have enlarged := edge i
    change G.Adj (rim i) (rim (i+1)) ∨ _ at enlarged
    exact enlarged.resolve_left absent
  have noDouble (i : Fin 33) : i+1+1≠i := by
    intro same
    have value := congrArg Fin.val same
    simp only [Fin.val_add] at value
    have below := i.isLt
    change ((i.val+1)%33+1)%33=i.val at value
    omega
  have unique (i : Fin 33) (absent : ¬G.Adj (rim i) (rim (i+1))) : i=gap := by
    rcases endpoints i absent with ⟨start,finish⟩|⟨start,finish⟩ <;>
      rcases endpoints gap missing with ⟨x,y⟩|⟨x,y⟩
    · exact once (start.trans x.symm)
    · exact False.elim (noDouble gap (by rw [←once (start.trans y.symm),once (finish.trans x.symm)]))
    · exact False.elim (noDouble gap (by rw [←once (start.trans y.symm),once (finish.trans x.symm)]))
    exact once (start.trans x.symm)
  let rotation (j : Fin 33) := (gap+1)+j
  have rotationOnce : Function.Injective rotation := by
    intro x y same
    exact add_left_cancel same
  have goesBack : rotation 32=gap := by
    dsimp [rotation]
    rw [add_assoc,show (1:Fin 33)+32=0 by decide,add_zero]
  let P : Path G.Adj (32+1) := {
    vertex := rim ∘ rotation
    injective := once.comp rotationOnce
    step := by
      intro i
      have step : rotation i.succ=rotation i.castSucc+1 := by
        rw [show i.succ=(i.castSucc : Fin 33)+1 by
          apply Fin.ext
          rw [Fin.val_add]
          exact (Nat.mod_eq_of_lt (by have := i.isLt;omega)).symm]
        exact (add_assoc _ _ _).symm
      change G.Adj (rim (rotation i.castSucc)) (rim (rotation i.succ))
      rw [step]
      by_contra no
      have same := rotationOnce ((unique _ no).trans goesBack.symm)
      have value := congrArg Fin.val same
      change i.val=32 at value
      have below := i.isLt
      omega }
  have onto : Function.Surjective P.vertex := by
    exact ((Fintype.bijective_iff_injective_and_card _).mpr ⟨P.injective,by simp [size]⟩).2
  have sum : 33≤TwoPathExtension.degree G.Adj (P.vertex 0)+
      TwoPathExtension.degree G.Adj (P.vertex 32) := by
    have partition (x : V) : TwoPathExtension.degree G.Adj x=G.degree x :=
      (G.card_neighborSet_eq_degree x)
    rw [partition,partition]
    change 33≤G.degree (rim (rotation 0))+G.degree (rim (rotation 32))
    rw [goesBack,show rotation 0=gap+1 by simp [rotation]]
    rcases endpoints gap missing with ⟨x,y⟩|⟨x,y⟩ <;> rw [x,y] <;> omega
  obtain ⟨j,near,far⟩ := endpoint_chords P onto sum
  obtain ⟨Q,closes⟩ := diracCycleFact% P j near far
  refine ⟨Q.vertex,Q.injective,?_⟩
  intro i
  by_cases last : i.val=32
  · have equal : i=32 := Fin.ext last
    subst i
    exact closes
  let k : Fin 32 := ⟨i.val,by have := i.isLt;omega⟩
  have left : k.castSucc=i := Fin.ext rfl
  have right : k.succ=i+1 := by
    apply Fin.ext
    rw [Fin.val_add]
    exact (Nat.mod_eq_of_lt (by have := i.isLt;omega)).symm
  have link : G.Adj (Q.vertex k.castSucc) (Q.vertex k.succ) := Q.step k
  rwa [left,right] at link

theorem complete {V : Type u} [Fintype V] (G : SimpleGraph V)
    (size : Fintype.card V=33)
    (choose_edge : ∀ H : SimpleGraph V,G≤H → (¬ ∀ x y : V,x≠y → H.Adj x y) →
      ∃ u v : V,u≠v ∧ ¬H.Adj u v ∧ 33≤H.degree u+H.degree v) : CycleOrder G := by
  classical
  let capacity := (⊤ : SimpleGraph V).edgeFinset.card
  have descend : ∀ k,∀ H : SimpleGraph V,G≤H → capacity-H.edgeFinset.card=k → CycleOrder H := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro H covered missingCount
      by_cases full : ∀ x y : V,x≠y → H.Adj x y
      · let index : Fin 33 ≃ V := (Fin.castOrderIso size.symm).toEquiv.trans (Fintype.equivFin V).symm
        exact ⟨index,index.injective,fun i=>full _ _ (fun same=>by
          have equal := congrArg Fin.val (index.injective same)
          rw [Fin.val_add] at equal
          change i.val=(i.val+1)%33 at equal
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
end Erdos556External.C33CycleClosure
end

-- C33LocalPaid
section
namespace Erdos556External.C33LocalPaid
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
    (checked : C46ClosureNumbers.Numeric 33 A.length (33-A.length) S.length d budget)
    (right : G.edgeCountIn (S++B)≤capB) (absent : ¬ExteriorBlockReduction.ContainsExact G 33) :
    G.edgeCountIn (A++S++B)≤capB+pairs (A++S).length-pairs S.length-(budget+1) := by
  classical
  obtain ⟨distinctA,distinctS,apart⟩ := List.nodup_append.mp (List.nodup_append.mp unique).1
  let U := A.toFinset
  let V := S.toFinset
  let r := 33-A.length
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
  change A.length+r=33 at size
  change r≤S.length at space
  have room : r≤V.card := by rwa [sizeV]
  obtain ⟨T,choose⟩ := C46TruncatedShore.prepare (r:=r) (target:=33) G U V separate room minimum cross
    (by simpa only [sizeV] using interior) (by simpa only [sizeU] using outer)
    (fun i=>by simpa only [sizeU,sizeV] using rank i)
  have order : Fintype.card T.Vertices=33 := by rw [T.order,sizeU,size]
  obtain ⟨rim,once,edges⟩ := C33CycleClosure.complete (T.graph G) order choose
  apply absent
  refine ⟨Subtype.val ∘ rim,?_ ,?_⟩
  · intro i j same
    exact once (Subtype.ext same)
  intro i
  have successor : Erdos556.next i=i+1 := by
    apply Fin.ext
    change (i.val+1)%33=(i.val+1)%33
    rfl
  rw [successor]
  exact edges i

#print axioms bound
end Erdos556External.C33LocalPaid
end

-- C33CrossingPaid
section
namespace Erdos556External.C33CrossingPaid
open SimpleGraph RamseyC9 Finset Erdos556External.Even47Numerics
open EvenSeparatorInsertion C46TruncatedShore
open scoped Classical BigOperators
set_option autoImplicit false

def Crossing (a r t d h : Nat) : Prop := a+r=32 ∧ C46ClosureNumbers.Ranked 33 a r t d h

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

private theorem path32 {n r : Nat} (G : Graph n) {A S : Finset (Fin n)} (T : Truncation A S r)
    (order : A.card+r=32)
    (closed : ∀ H : SimpleGraph T.Vertices,T.graph G≤H →
      (¬ ∀ x y : T.Vertices,x≠y → H.Adj x y) →
      ∃ x y : T.Vertices,x≠y ∧ ¬H.Adj x y ∧ 33≤H.degree x+H.degree y)
    (a b : T.Vertices) (ne : a≠b) : ∃ P : G.SimplePath 31 a.val b.val,∀ j,P.vertex j∈T.carrier := by
  classical
  have sized : Fintype.card T.Vertices=32 := T.order.trans order
  obtain ⟨W⟩ := HamiltonConnectedClosure.prescribed (T.graph G) (by omega) a b ne (by
    intro H covered incomplete
    obtain ⟨x,y,diff,absent,budget⟩ := closed H covered incomplete
    exact ⟨x,y,diff,absent,by omega⟩)
  let label : Fin 32→Fin n := fun i=>(W.vertex (Fin.cast sized.symm i)).val
  have distinct : Function.Injective label := by
    intro i j eq
    have same := W.vertex.injective (Subtype.ext eq)
    exact Fin.ext (congrArg (fun j : Fin (Fintype.card T.Vertices)=>j.val) same)
  have firstAt : label 0=a.val := congrArg Subtype.val W.starts
  have lastAt : label (Fin.last 31)=b.val := by
    have eq : Fin.cast sized.symm (Fin.last 31)=⟨Fintype.card T.Vertices-1,by omega⟩ := Fin.ext (by simp;omega)
    unfold label
    rw [eq,W.ends]
  have linked (i : Fin 31) : G.Adj (label i.castSucc) (label i.succ) := by
    have room : i.val+1<Fintype.card T.Vertices := by have := i.isLt;omega
    exact W.edge i.val room
  exact ⟨⟨label,distinct,firstAt,lastAt,linked⟩,fun i=>mem_toList.mp (W.vertex (Fin.cast sized.symm i)).property⟩

private theorem join {n r : Nat} (G : Graph n) {A S : Finset (Fin n)} (T : Truncation A S r)
    (order : A.card+r=32)
    (closed : ∀ H : SimpleGraph T.Vertices,T.graph G≤H →
      (¬ ∀ x y : T.Vertices,x≠y → H.Adj x y) →
      ∃ x y : T.Vertices,x≠y ∧ ¬H.Adj x y ∧ 33≤H.degree x+H.degree y)
    (a b x : Fin n) (aT : a∈T.picked) (bT : b∈T.picked) (fresh : x∉T.carrier)
    (ne : a≠b) (xa : G.Adj x a) (xb : G.Adj x b) : ExteriorBlockReduction.ContainsExact G 33 := by
  classical
  let alpha : T.Vertices := ⟨a,mem_toList.mpr (mem_union_right A aT)⟩
  let beta : T.Vertices := ⟨b,mem_toList.mpr (mem_union_right A bT)⟩
  obtain ⟨P,onP⟩ := path32 G T order closed alpha beta (fun eq=>ne (congrArg Subtype.val eq))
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
    have value := congrArg (fun k : Fin 32=>k.val) fixed
    change i.val=31 at value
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
    (avoid : ¬ExteriorBlockReduction.ContainsExact G 33) :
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
  obtain ⟨T,closed⟩ := prepare (target:=33) (r:=r) (d:=d) (budget:=budget) G U V apart
    (by simpa only [sizeV] using space) low missed
    (by simpa only [sizeV] using big) (by simpa only [sizeU] using outer)
    (fun i=>by simpa only [sizeU,sizeV] using ranked i)
  have exactOrder : U.card+r=32 := by rwa [sizeU]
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

end Erdos556External.C33CrossingPaid
end

-- C33BridgeNumbers
section
namespace Erdos556External.C33BridgeNumbers
open Even47Numerics
set_option autoImplicit false

inductive Witness (a t b d h : Nat) : Prop where
  | adaptive (lower k : Nat) : C33AdaptiveCut.Ready a t b d h lower k → Witness a t b d h
  | far (lower k : Nat) : C33FarCut.Ready a t b d h lower k → Witness a t b d h
  | near (j c contacts : Nat) : C33NearCut.Ready a t b d h j c contacts → Witness a t b d h
  | pack (tracks : Nat) : C33PackedPaid.Ready a t b d h tracks → Witness a t b d h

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
    a+C33AdaptiveCut.reach k≤30 ∧ 30-a-lower+2≤t) &&
  leftCheck a (d-t) h &&
  (List.range (30-a-lower)).all fun j => decide (2*(h/(t-2-(30-a-lower)+j+1))+j<a-1)

private theorem adaptive_sound {a t b d h lower k : Nat}
    (ok : adaptiveCheck a t b d h lower k=true) : Witness a t b d h := by
  obtain ⟨firstParts,ranks⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨numbers,left⟩ := Bool.and_eq_true_iff.mp firstParts
  obtain ⟨few,asize,bsize,degree,mode,more,short,roomA,roomT⟩ :
      4<t ∧ 3≤a ∧ b<6*(d-t) ∧ 2≤d-t ∧ (lower=1 ∨ (lower=2 ∧ h+2≤a ∧ k=6)) ∧ 4≤k ∧
        b<k*((d-t)+1) ∧ a+C33AdaptiveCut.reach k≤30 ∧ 30-a-lower+2≤t := of_decide_eq_true numbers
  refine .adaptive lower k ⟨few,asize,bsize,degree,mode,more,short,roomA,roomT,left_sound left,?_⟩
  intro i hi
  exact of_decide_eq_true (List.all_eq_true.mp ranks i (List.mem_range.mpr hi))

private def exceptional (a t b d h : Nat) : Prop :=
  (a,t,b,d,h) ∈ [(14,16,47,26,0),
    (16,17,46,26,29),
    (15,17,59,26,5),
    (23,13,31,25,61),
    (22,15,33,25,56),
    (21,16,34,24,53),
    (19,17,35,24,40),
    (21,16,35,24,49),
    (16,17,45,24,23),
    (17,17,44,24,26),
    (18,17,43,24,31),
    (19,17,43,26,41),
    (20,17,42,26,49),
    (17,16,47,24,22),
    (16,17,47,24,7),
    (18,16,47,24,32),
    (19,16,46,24,35),
    (16,17,48,24,8),
    (17,17,47,24,17),
    (19,16,47,24,43),
    (20,16,46,24,47),
    (21,16,45,24,53),
    (15,17,50,24,0),
    (16,17,49,24,8),
    (15,17,51,24,1),
    (16,17,50,24,9),
    (19,17,47,24,40),
    (21,15,48,24,47),
    (15,17,52,24,2),
    (16,17,51,24,10),
    (22,15,48,24,60),
    (15,17,53,24,3),
    (16,17,52,24,11),
    (15,17,54,24,3),
    (16,17,53,24,12),
    (15,17,55,24,3),
    (16,17,54,24,12),
    (15,17,56,25,3),
    (16,17,55,25,11),
    (19,17,52,25,43),
    (15,17,57,25,4),
    (16,17,56,25,11),
    (19,17,53,25,43),
    (15,17,58,25,5),
    (16,17,57,25,12),
    (16,17,58,26,12),
    (17,17,57,26,20),
    (15,17,60,25,6),
    (16,17,59,25,13),
    (15,17,61,26,4),
    (16,17,60,26,13),
    (17,17,59,26,21),
    (20,17,56,26,51),
    (15,17,62,26,4),
    (16,17,61,26,11),
    (20,17,57,26,51),
    (15,17,63,26,2),
    (16,17,62,26,11),
    (20,17,58,26,51),
    (15,17,64,26,0),
    (16,17,63,26,9),
    (20,17,59,26,51),
    (16,17,64,27,6),
    (20,17,60,27,50),
    (16,17,65,27,3),
    (20,17,61,27,47),
    (16,17,66,27,0),
    (20,17,62,27,46),
    (21,17,62,27,57),
    (16,20,72,30,7),
    (16,20,73,30,3),
    (15,21,73,30,8),
    (16,21,72,30,19),
    (16,21,76,31,0),
    (15,22,77,31,1),
    (16,22,76,31,12),
    (16,23,80,32,8),
    (16,24,84,33,9),
    (21,14,30,25,60),
    (15,17,46,24,22)]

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
  · exact .far 3 5 C33FarCutCells.order77_1
  · exact .far 2 5 C33FarCutCells.order79_2
  · exact .far 2 6 C33FarCutCells.order91_3
  · exact .near 61 0 6 C33NearCutCells.order67_1
  · exact .near 54 1 6 C33NearCutCells.order70_2
  · exact .near 47 5 6 C33NearCutCells.order71_3
  · exact .near 38 1 6 C33NearCutCells.order71_4
  · exact .near 47 1 6 C33NearCutCells.order72_5
  · exact .near 23 0 6 C33NearCutCells.order78_6
  · exact .near 26 0 6 C33NearCutCells.order78_7
  · exact .near 31 0 6 C33NearCutCells.order78_8
  · exact .near 40 0 6 C33NearCutCells.order79_9
  · exact .near 44 4 6 C33NearCutCells.order79_10
  · exact .near 22 0 6 C33NearCutCells.order80_11
  · exact .near 7 0 6 C33NearCutCells.order80_12
  · exact .near 32 0 6 C33NearCutCells.order81_13
  · exact .near 35 0 6 C33NearCutCells.order81_14
  · exact .near 8 0 7 C33NearCutCells.order81_15
  · exact .near 17 0 6 C33NearCutCells.order81_16
  · exact .near 39 3 6 C33NearCutCells.order82_17
  · exact .near 43 3 6 C33NearCutCells.order82_18
  · exact .near 47 5 6 C33NearCutCells.order82_19
  · exact .near 0 0 7 C33NearCutCells.order82_20
  · exact .near 8 0 7 C33NearCutCells.order82_21
  · exact .near 1 0 7 C33NearCutCells.order83_22
  · exact .near 9 0 7 C33NearCutCells.order83_23
  · exact .near 38 1 6 C33NearCutCells.order83_24
  · exact .near 47 0 6 C33NearCutCells.order84_25
  · exact .near 2 0 7 C33NearCutCells.order84_26
  · exact .near 10 0 7 C33NearCutCells.order84_27
  · exact .near 53 6 6 C33NearCutCells.order85_28
  · exact .near 3 0 7 C33NearCutCells.order85_29
  · exact .near 11 0 7 C33NearCutCells.order85_30
  · exact .near 3 0 7 C33NearCutCells.order86_31
  · exact .near 12 0 7 C33NearCutCells.order86_32
  · exact .near 3 0 7 C33NearCutCells.order87_33
  · exact .near 12 0 7 C33NearCutCells.order87_34
  · exact .near 3 0 7 C33NearCutCells.order88_35
  · exact .near 11 0 7 C33NearCutCells.order88_36
  · exact .near 39 3 6 C33NearCutCells.order88_37
  · exact .near 4 0 7 C33NearCutCells.order89_38
  · exact .near 11 0 7 C33NearCutCells.order89_39
  · exact .near 39 3 6 C33NearCutCells.order89_40
  · exact .near 5 0 7 C33NearCutCells.order90_41
  · exact .near 12 0 7 C33NearCutCells.order90_42
  · exact .near 12 0 6 C33NearCutCells.order91_43
  · exact .near 20 0 6 C33NearCutCells.order91_44
  · exact .near 6 0 7 C33NearCutCells.order92_45
  · exact .near 13 0 7 C33NearCutCells.order92_46
  · exact .near 4 0 7 C33NearCutCells.order93_47
  · exact .near 13 0 7 C33NearCutCells.order93_48
  · exact .near 21 0 6 C33NearCutCells.order93_49
  · exact .near 44 6 6 C33NearCutCells.order93_50
  · exact .near 4 0 7 C33NearCutCells.order94_51
  · exact .near 11 0 7 C33NearCutCells.order94_52
  · exact .near 44 6 6 C33NearCutCells.order94_53
  · exact .near 2 0 7 C33NearCutCells.order95_54
  · exact .near 11 0 7 C33NearCutCells.order95_55
  · exact .near 44 6 6 C33NearCutCells.order95_56
  · exact .near 0 0 7 C33NearCutCells.order96_57
  · exact .near 9 0 7 C33NearCutCells.order96_58
  · exact .near 44 6 6 C33NearCutCells.order96_59
  · exact .near 6 0 6 C33NearCutCells.order97_60
  · exact .near 44 5 6 C33NearCutCells.order97_61
  · exact .near 3 0 6 C33NearCutCells.order98_62
  · exact .near 44 2 6 C33NearCutCells.order98_63
  · exact .near 0 0 7 C33NearCutCells.order99_64
  · exact .near 44 1 6 C33NearCutCells.order99_65
  · exact .near 49 7 6 C33NearCutCells.order100_66
  · exact .near 7 0 7 C33NearCutCells.order108_67
  · exact .near 3 0 7 C33NearCutCells.order109_68
  · exact .near 8 0 8 C33NearCutCells.order109_69
  · exact .near 19 0 8 C33NearCutCells.order109_70
  · exact .near 0 0 7 C33NearCutCells.order113_71
  · exact .near 1 0 8 C33NearCutCells.order114_72
  · exact .near 12 0 8 C33NearCutCells.order114_73
  · exact .near 8 0 9 C33NearCutCells.order119_74
  · exact .near 9 0 9 C33NearCutCells.order124_75
  · exact .pack 4 C33PackedCells.order65_1
  exact .pack 4 C33PackedCells.order78_2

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

def Local (a t d h : Nat) : Prop := C46ClosureNumbers.Numeric 33 (a-t) (33-(a-t)) t d h

def Crossing (f : Nat → Nat) (s d t a b h : Nat) : Prop :=
  C33CrossingPaid.Crossing (a-t) (32-(a-t)) t d h ∧
    pairs a+f (b-t)+(b-t)*(t-(32-(a-t))+1)≤f s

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
  C51HamiltonPaidDispatch.Paid 33 f s d t a b ∨ Side f s d t a b ∨ Side f s d t b a

def sideCheck (f : Nat → Nat) (s d t a b : Nat) : Bool :=
  let h := f b+pairs a-pairs t-(f s+1)
  decide (f b+pairs a-pairs t-(h+1)≤f s) &&
    (check (a-t) t (b-t) d h || (decide (Local a t d h) || decide (Crossing f s d t a b h)))

def reflects (f : Nat → Nat) (s d t a b : Nat) : Bool :=
  C51HamiltonPaidDispatch.reflects 33 f s d t a b || (sideCheck f s d t a b || sideCheck f s d t b a)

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
end Erdos556External.C33BridgeNumbers
end

-- C33RankedProfileChecks
section
namespace Erdos556External.C33RankedProfileChecks

open C33RankedProfileData
set_option autoImplicit false

def width (s t : Nat) : Nat := (s+t)/2+1-(degree s+1)

def plainRow (s t : Nat) : Bool :=
  (List.range (width s t)).all fun j =>
    let a := degree s+1+j
    decide (ceiling a + ceiling (s+t-a)≤ceiling s)

def row (s t : Nat) : Bool :=
  (List.range (width s t)).all fun j =>
    let a := degree s+1+j
    C33BridgeNumbers.reflects ceiling s (degree s) t a (s+t-a)

def verified (s : Nat) : Bool :=
  plainRow s (plainThrough s) &&
    (List.range (links s - (plainThrough s+1))).all fun i => row s (plainThrough s+1+i)

end Erdos556External.C33RankedProfileChecks
end
