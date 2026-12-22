module
import all C51RankedJoinPath
import all C43CutPortals
import all C47ThinShoreClosure
import all C51ActualCutShores
import all C47CutBridgeAssembly
import all EvenSeparatorDeficit
import all Erdos556External.Even47GraphCaps

/-! Use either the internal missing-edge budget or the complementary cross budget. -/
namespace Erdos556External.C37NearCut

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
  pathRoom : a+2≤34
  cutRoom : 34-a-1+2+c≤t
  hamilton : ∀ z,d-t≤z → 2*z≤a → 2*j<(a-1-z)*z
  ranks : ∀ i,i<34-a-1 → 2*(h/(t-2-(34-a-1)+i+1))+i<a-1
  splitBudget : h≤j+c+1
  cross : a+3≤d-t+(a-c)
  bulk : ∀ q,1≤q → q≤2 → a+(34-a-q)+3≤2*(d-t+(34-a-q)+2)
  outer : (a+(34-a-1)+3≤2*a ∨ h≤j)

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
    ExteriorBlockReduction.ContainsExact ambient 37 := by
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
  let r := 34-A.length-q
  have rLeast : r≤34-A.length-1 := by dsimp [r];omega
  have enoughA : 3≤L.card := by rw [lSize];exact ready.leftSize
  have enoughT : r+2+c≤T.card := by rw [tSize];have limit := ready.cutRoom;omega
  have room (i : Nat) (hi : i<r) : 2*(h/(T.card-2-r+i+1))+i<L.card-1 := by
    rw [lSize,tSize]
    have budget := ready.ranks i (hi.trans_le rLeast)
    have smaller : S.length-2-(34-A.length-1)+i+1≤S.length-2-r+i+1 := by omega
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
  have length : L.card+r+1+(q+2)=37 := by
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
    (avoid : ¬ExteriorBlockReduction.ContainsExact ambient 37)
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
end Erdos556External.C37NearCut
