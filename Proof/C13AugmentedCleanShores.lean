module
import all C13CleanShoreByAttachment

/-! Christian Hissibini, private. At orders 37 and 38, two disjoint
augmented sides have order nineteen. Their only possible blue edges
are within their auxiliary sets, and eight fresh witnesses remain. -/
namespace Erdos556External.C13AugmentedCleanShores

open RamseyC9 C13PathBlockDecomposition
open C13BipartiteBlock (StableCap)
open C13BipartiteDefects (side member independent)
set_option autoImplicit false

structure Augmented (G : Graph 49) (r : Nat) where
  a : Finset (Fin 49)
  b : Finset (Fin 49)
  auxA : Finset (Fin 49)
  auxB : Finset (Fin 49)
  witnesses : Finset (Fin 49)
  aCount : a.card=r-20
  bCount : b.card=r-20
  auxACount : auxA.card=39-r
  auxBCount : auxB.card=39-r
  witnessCount : witnesses.card=r-29
  ownA : Disjoint a auxA
  ownB : Disjoint b auxB
  sidesApart : Disjoint (a∪auxA) (b∪auxB)
  freshA : Disjoint witnesses (a∪auxA)
  freshB : Disjoint witnesses (b∪auxB)
  cleanA : ∀ u∈a,∀ v∈a∪auxA∪witnesses,¬G.Adj u v
  cleanB : ∀ u∈b,∀ v∈b∪auxB∪witnesses,¬G.Adj u v

theorem recruit {G : Graph 49} (C : Blocks G) (B : VertexSubset 49)
    (selected : B∈C.decomposition.blocks) (lower : 37≤B.order) (upper : B.order≤38)
    (stable : StableCap G 20) (bipartite : (G.induced B.vertex).Bipartite) :
    Nonempty (Augmented G B.order) := by
  classical
  obtain ⟨part,proper⟩ := bipartite
  let left := C13CleanShoreByAttachment.clean G B part false
  let right := C13CleanShoreByAttachment.clean G B part true
  obtain ⟨I,inLeft,iCount⟩ := Finset.exists_subset_card_eq
    (C13CleanShoreByAttachment.clean_minimum C B selected stable part proper false)
  obtain ⟨J,inRight,jCount⟩ := Finset.exists_subset_card_eq
    (C13CleanShoreByAttachment.clean_minimum C B selected stable part proper true)
  let label : Fin B.order ↪ Fin 49 := ⟨B.vertex,B.injective⟩
  let A := I.map label
  let Q := J.map label
  let outside := (Finset.univ : Finset (Fin 49)) \ Finset.univ.map label
  have sizeOutside : outside.card=49-B.order := by
    unfold outside
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_map,Finset.card_univ,Finset.card_univ]
    simp
  have physicalOutside (x : Fin 49) (home : x∈outside) : ∀ i,B.vertex i≠x := by
    intro i eq
    exact (Finset.mem_sdiff.mp home).2 (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,eq⟩)
  obtain ⟨Y,yOut,yCard⟩ := Finset.exists_subset_card_eq (show 39-B.order≤outside.card by omega)
  let later := outside \ Y
  have laterCard : later.card=10 := by
    rw [Finset.card_sdiff_of_subset yOut,sizeOutside,yCard]
    omega
  obtain ⟨Z,zOut,zCard⟩ := Finset.exists_subset_card_eq (show 39-B.order≤later.card by omega)
  let W := later \ Z
  have witnessCard : W.card=B.order-29 := by
    rw [Finset.card_sdiff_of_subset zOut,laterCard,zCard]
    omega
  have further (x : Fin 49) (mem : x∈later) : x∈outside := (Finset.mem_sdiff.mp mem).1
  have wLater (x : Fin 49) (mem : x∈W) : x∈later := (Finset.mem_sdiff.mp mem).1
  have leftData (i : Fin B.order) (memberI : i∈I) :
      i∈side part false ∧ ∀ x,(∀ k,B.vertex k≠x) → ¬G.Adj x (B.vertex i) := by
    exact (Finset.mem_filter.mp (inLeft memberI))
  have rightData (i : Fin B.order) (memberJ : i∈J) :
      i∈side part true ∧ ∀ x,(∀ k,B.vertex k≠x) → ¬G.Adj x (B.vertex i) := by
    exact (Finset.mem_filter.mp (inRight memberJ))
  have coreApart : Disjoint A Q := by
    apply Finset.disjoint_left.mpr
    intro x hA hB
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hA
    obtain ⟨j,hj,eq⟩ := Finset.mem_map.mp hB
    have same := label.injective eq
    have a := (member part false _).mp (leftData i hi).1
    have b := (member part true _).mp (rightData j hj).1
    simp [same,a] at b
  have outsideApart (S : Finset (Fin B.order)) (T : Finset (Fin 49)) (sub : T⊆outside) :
      Disjoint (S.map label) T := Finset.disjoint_left.mpr (by
    intro x mem off
    obtain ⟨i,_,eq⟩ := Finset.mem_map.mp mem
    exact physicalOutside x (sub off) i eq)
  have disjYZ : Disjoint Y Z := Finset.disjoint_left.mpr (by
    intro x hy hz
    exact (Finset.mem_sdiff.mp (zOut hz)).2 hy)
  have ownA := outsideApart I Y yOut
  have ownB := outsideApart J Z (fun x h=>further x (zOut h))
  have acrossA := outsideApart I Z (fun x h=>further x (zOut h))
  have acrossB := outsideApart J Y yOut
  have restA := outsideApart I W (fun x h=>further x (wLater x h))
  have restB := outsideApart J W (fun x h=>further x (wLater x h))
  have restY : Disjoint W Y := Finset.disjoint_left.mpr (by
    intro x hw hy
    exact (Finset.mem_sdiff.mp (wLater x hw)).2 hy)
  have restZ : Disjoint W Z := Finset.disjoint_left.mpr (by
    intro x hw hz
    exact (Finset.mem_sdiff.mp hw).2 hz)
  refine ⟨⟨A,Q,Y,Z,W,?_,?_,yCard,zCard,witnessCard,ownA,ownB,?_,?_,?_,?_,?_⟩⟩
  · simpa only [A,Finset.card_map] using iCount
  · simpa only [Q,Finset.card_map] using jCount
  · exact Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨coreApart,acrossA⟩,
      Finset.disjoint_union_right.mpr ⟨acrossB.symm,disjYZ⟩⟩
  · exact Finset.disjoint_union_right.mpr ⟨restA.symm,restY⟩
  · exact Finset.disjoint_union_right.mpr ⟨restB.symm,restZ⟩
  · intro u hu v hv
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hu
    rcases Finset.mem_union.mp hv with joined|reserved
    · rcases Finset.mem_union.mp joined with core|aux
      · obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp core
        exact independent (G.induced B.vertex) part proper false i (leftData i hi).1 j (leftData j hj).1
      exact fun edge=>(leftData i hi).2 v (physicalOutside v (yOut aux)) (G.symmetric edge)
    exact fun edge=>(leftData i hi).2 v (physicalOutside v (further v (wLater v reserved))) (G.symmetric edge)
  intro u hu v hv
  obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hu
  rcases Finset.mem_union.mp hv with joined|reserved
  · rcases Finset.mem_union.mp joined with core|aux
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp core
      exact independent (G.induced B.vertex) part proper true i (rightData i hi).1 j (rightData j hj).1
    exact fun edge=>(rightData i hi).2 v (physicalOutside v (further v (zOut aux))) (G.symmetric edge)
  exact fun edge=>(rightData i hi).2 v (physicalOutside v (further v (wLater v reserved))) (G.symmetric edge)

#print axioms recruit
end Erdos556External.C13AugmentedCleanShores
