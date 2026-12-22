module
import all C51RankedJoinPath
import all C51SixCutContacts
import all C51ActualCutShores
import all C51CutBridgeAssembly
import all EvenSeparatorDeficit

/-! A whole cut can be paid by joining a short component path to a ranked
Hamiltonian path in the other shore. -/
namespace Erdos556External.C51RankedBridgeCut

open Erdos556 SimpleGraph RamseyC9 Finset SeparatorGeometry EvenSeparatorInsertion
open scoped Classical BigOperators
universe u
set_option autoImplicit false

structure Ready (a t b d h lower : Nat) : Prop where
  few : 4<t
  leftSize : 3≤a
  rightWide : b<6*(d-t)
  degree : 2≤d-t
  lowerMode : lower=1 ∨ (lower=2 ∧ h+2≤a)
  pathRoom : a+14≤48
  cutRoom : 48-a-lower+2≤t
  hamilton : ∀ z,d-t≤z → 2*z≤a → 2*h<(a-1-z)*z
  ranks : ∀ j,j<48-a-lower → 2*(h/(t-2-(48-a-lower)+j+1))+j<a-1

theorem cycle {V : Type u} [Fintype V] {n d h lower : Nat}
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
    (ready : Ready A.length S.length R.length d h lower) :
    ExteriorBlockReduction.ContainsExact ambient 51 := by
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
      ∃ q : Nat,lower≤q ∧ q≤14 ∧ Nonempty (ComponentPath B.toSimpleGraph q x y) := by
    rcases ready.lowerMode with rfl | ⟨rfl,spare⟩
    · obtain ⟨s,t,a,b,x,y,different,ab,sa,tb,sx,ty,walk⟩ := C51SixCutContacts.paired
        G D B C sides.different minimal fewD smallB (stock B) (stock C) (minimumComponent B)
      have neq : embed b.val.val≠embed a.val.val :=
        fun equal => ab (Subtype.ext (Subtype.ext (embed.injective equal.symm)))
      exact ⟨s,t,x,y,different,sx,ty,⟨embed b.val.val,mapLeft b,embed a.val.val,mapLeft a,neq,
        (relation t.val b.val.val).1 tb,(relation s.val a.val.val).1 sa⟩,walk⟩
    · obtain ⟨s,t,x,y,different,sx,ty,walk⟩ := C51SixCutContacts.route
        G D B C sides.different minimal fewD ready.degree smallB (minimumComponent B)
      have enough : h+2≤L.card := by rwa [lSize]
      have links := C51RankedJoinPath.contacts ambient L T (embed t.val) (embed s.val)
        (mapCut t) (mapCut s) enough smallCross
      exact ⟨s,t,x,y,different,sx,ty,links,walk⟩
  obtain ⟨s,t,x,y,st,sx,ty,links,q,low,high,⟨back⟩⟩ := portal
  let r := 48-A.length-q
  have rLeast : r≤48-A.length-lower := by dsimp [r];omega
  have enoughA : 3≤L.card := by rw [lSize];exact ready.leftSize
  have enoughT : r+2≤T.card := by rw [tSize];exact (Nat.add_le_add_right rLeast 2).trans ready.cutRoom
  have hamilton (z : Nat) (lo : δ≤z) (hi : 2*z≤L.card) :
      2*(EdgeDeficitBudget.missing ambient).edgeCountIn L.toList<(L.card-1-z)*z := by
    rw [lSize] at hi ⊢
    exact (Nat.mul_le_mul_left 2 smallMissing).trans_lt (ready.hamilton z lo hi)
  have room (i : Nat) (hi : i<r) : 2*(h/(T.card-2-r+i+1))+i<L.card-1 := by
    rw [lSize,tSize]
    have budget := ready.ranks i (hi.trans_le rLeast)
    have smaller : S.length-2-(48-A.length-lower)+i+1≤S.length-2-r+i+1 := by omega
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
  have length : L.card+r+1+(q+2)=51 := by
    have maxA := ready.pathRoom
    rw [lSize]
    dsimp [r]
    omega
  exact C51CutBridgeAssembly.closes G ambient embed (fun x y => (relation x y).1) D B (L∪T)
    s t st x y sx ty back lead apart (by omega) length

#print axioms cycle
end Erdos556External.C51RankedBridgeCut
