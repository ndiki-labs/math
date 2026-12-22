module
import all Erdos556External.RobustSeedCore
import all Erdos556External.WitnessHamilton798

/-! Private #556, Christian Hissibini.
r85 recruitment's reduction to exactly m witnesses, via a structural
robust core. The core bound216 plus two prescribed vertices
requires218<=m; thus it suffices for all coupled orders291--1498. No weak-transition
optimization or marked internal edge is supplied by this theorem.
-/
namespace Erdos556External.PrescribedSuborder

open SimpleGraph
open scoped Classical
universe u

theorem deletion_within {V : Type u} [Finite V] (G : SimpleGraph V) (E : Finset V)
    (deletion : ∀ S : Finset V, S.card ≤ 2 →
      (G.induce {v | v ∈ E ∧ v ∉ S}).Connected) :
    ∀ T : Set {v : V // v ∈ E}, T.ncard < 3 →
      ((G.induce (E : Set V)).induce Tᶜ).Connected := by
  classical
  intro T small
  let removed := T.toFinite.toFinset.image Subtype.val
  have removedFew : removed.card ≤ 2 := by
    have card : removed.card=T.ncard := by
      dsimp only [removed]
      rw [Finset.card_image_of_injective _ Subtype.val_injective]
      exact (Set.ncard_eq_toFinset_card T).symm
    omega
  let U : Set V := {v | v ∈ E ∧ v ∉ removed}
  have connected : (G.induce U).Connected := deletion removed removedFew
  let lift : U → {v : {v : V // v ∈ E} // v ∉ T} := fun x =>
    ⟨⟨x.val,x.property.1⟩,by
      intro member
      apply x.property.2
      exact Finset.mem_image.mpr ⟨⟨x.val,x.property.1⟩,by simpa using member,rfl⟩⟩
  let hom : (G.induce U) →g ((G.induce (E : Set V)).induce Tᶜ) := {
    toFun := lift
    map_rel' := fun h => h }
  have onto : Function.Surjective hom := by
    intro y
    have free : y.val.val ∉ removed := by
      intro hit
      obtain ⟨z,hz,equal⟩ := Finset.mem_image.mp hit
      apply y.property
      have inT : z ∈ T := by simpa using hz
      have same : z=y.val := Subtype.ext equal
      exact same ▸ inT
    exact ⟨⟨y.val.val,y.val.property,free⟩,rfl⟩
  exact connected.map hom onto

theorem exists_prescribed_order {V : Type u} [Fintype V] (G : SimpleGraph V)
    (independenceTwo : ∀ S : Set V, G.IsIndepSet S → S.ncard ≤ 2)
    (deletion : ∀ S : Set V, S.ncard < 3 → (G.induce Sᶜ).Connected)
    (m : Nat) (large : 218 ≤ m) (enough : m ≤ Fintype.card V)
    (a b : V) (different : a ≠ b) :
    ∃ order : List V, order.Nodup ∧ Erdos556Splices.Chain G.Adj order ∧
      order.length=m ∧ order.head?=some a ∧ order.getLast?=some b := by
  classical
  obtain ⟨core,coreFew,robust⟩ := RobustSeedCore.exists_robust_core G independenceTwo deletion
  have markedFew : (core ∪ {a,b}).card ≤ m := by
    have count := Finset.card_union_le core ({a,b} : Finset V)
    rw [Finset.card_pair different] at count
    omega
  obtain ⟨E,contains,_,size⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ (core ∪ {a,b})) markedFew (by simpa using enough)
  have coreIn : core ⊆ E := Finset.subset_union_left.trans contains
  have aIn : a ∈ E := contains (Finset.mem_union_right _ (by simp))
  have bIn : b ∈ E := contains (Finset.mem_union_right _ (by simp))
  let H := G.induce (E : Set V)
  letI : DecidableEq {v : V // v ∈ E} := fun x y => Classical.propDecidable (x=y)
  have connected := deletion_within G E (robust E coreIn)
  have independent := ShortAlphaTwoPaths.independence_induce G independenceTwo E
  obtain ⟨p,hp⟩ := Erdos556External.threeConnectedAlphaTwo H connected independent
    ⟨a,aIn⟩ ⟨b,bIn⟩ (fun h => different (congrArg Subtype.val h))
  let order := p.support.map Subtype.val
  have distinct : order.Nodup := hp.isPath.support_nodup.map Subtype.val_injective
  have count : order.length=m := by
    rw [List.length_map,hp.length_support]
    simpa using size
  refine ⟨order,distinct,?_,count,?_,?_⟩
  · exact WitnessHamilton798.mappedSupportChain H G.Adj Subtype.val (fun _ _ h => h) p
  · change (p.support.map Subtype.val).head?=some a
    rw [List.head?_map,List.head?_eq_some_head p.support_ne_nil,p.head_support]
    rfl
  · change (p.support.map Subtype.val).getLast?=some b
    rw [List.getLast?_map,List.getLast?_eq_some_getLast p.support_ne_nil,p.getLast_support]
    rfl

#check deletion_within
#print axioms deletion_within
#check exists_prescribed_order
#print axioms exists_prescribed_order

end Erdos556External.PrescribedSuborder
