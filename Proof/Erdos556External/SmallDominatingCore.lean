module
import all Erdos556External.FiniteCutBridge

/-! Private structural recruitment, Christian Hissibini.
r85's <=6 seed for the <=216 three-connected core can be obtained by
three successive maximal independent sets. This avoids formalizing an
auxiliary greedy coloring. The conclusion concerns actual neighbors in G.
-/
namespace Erdos556External.SmallDominatingCore

open SimpleGraph
open scoped Classical
universe u

theorem maximalIndependent_dominates {V : Type u} (G : SimpleGraph V)
    {I : Set V} (maximal : Maximal G.IsIndepSet I) {x : V} (outside : x ∉ I) :
    ∃ y ∈ I, G.Adj x y := by
  classical
  by_contra absent
  push_neg at absent
  have bigger : G.IsIndepSet (insert x I) := by
    intro a ha b hb different
    rcases ha with rfl | ha
    · rcases hb with rfl | hb
      · exact fun _ => different rfl
      · exact absent b hb
    · rcases hb with rfl | hb
      · exact fun edge => absent a ha edge.symm
      · exact maximal.1 ha hb different
  exact outside (maximal.2 bigger (Set.subset_insert _ _) (Set.mem_insert _ _))

theorem independentDominatingWithin {V : Type u} [Finite V] (G : SimpleGraph V) (U : Set V) :
    ∃ I : Set V, I ⊆ U ∧ G.IsIndepSet I ∧
      ∀ x ∈ U, x ∉ I → ∃ y ∈ I, G.Adj x y := by
  classical
  let H := G.induce U
  obtain ⟨s,hs⟩ := H.maximumIndepSet_exists
  have maximal := hs.isMaximalIndepSet s
  let I : Set V := Subtype.val '' (s : Set U)
  refine ⟨I,?_,?_,?_⟩
  · rintro x ⟨x',_,rfl⟩
    exact x'.property
  · rintro x ⟨x',hx,rfl⟩ y ⟨y',hy,rfl⟩ different
    exact maximal.1 hx hy (fun h => different (congrArg Subtype.val h))
  · intro x hx outside
    have notIn : (⟨x,hx⟩ : U) ∉ (s : Set U) := by
      intro h
      exact outside ⟨⟨x,hx⟩,h,rfl⟩
    obtain ⟨y,hy,adjacent⟩ := maximalIndependent_dominates H maximal notIn
    exact ⟨y.val,⟨y,hy,rfl⟩,adjacent⟩

theorem exists_threeDominating_six {V : Type u} [Finite V] (G : SimpleGraph V)
    (independenceTwo : ∀ S : Set V, G.IsIndepSet S → S.ncard ≤ 2) :
    ∃ D : Set V, D.ncard ≤ 6 ∧
      ∀ x : V, x ∉ D → ∃ a ∈ D, ∃ b ∈ D, ∃ c ∈ D,
        a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ G.Adj x a ∧ G.Adj x b ∧ G.Adj x c := by
  classical
  obtain ⟨I₁,_,ind₁,dom₁⟩ := independentDominatingWithin G Set.univ
  obtain ⟨I₂,sub₂,ind₂,dom₂⟩ := independentDominatingWithin G I₁ᶜ
  obtain ⟨I₃,sub₃,ind₃,dom₃⟩ := independentDominatingWithin G (I₁ ∪ I₂)ᶜ
  let D := I₁ ∪ I₂ ∪ I₃
  have size₁ := independenceTwo I₁ ind₁
  have size₂ := independenceTwo I₂ ind₂
  have size₃ := independenceTwo I₃ ind₃
  refine ⟨D,?_,?_⟩
  · have first := Set.ncard_union_le I₁ I₂
    have second := Set.ncard_union_le (I₁∪I₂) I₃
    change (I₁∪I₂∪I₃).ncard ≤ 6
    omega
  · intro x outside
    have out₁ : x ∉ I₁ := fun h => outside (Or.inl (Or.inl h))
    have out₂ : x ∉ I₂ := fun h => outside (Or.inl (Or.inr h))
    have out₃ : x ∉ I₃ := fun h => outside (Or.inr h)
    obtain ⟨a,ha,xa⟩ := dom₁ x (Set.mem_univ _) out₁
    obtain ⟨b,hb,xb⟩ := dom₂ x out₁ out₂
    obtain ⟨c,hc,xc⟩ := dom₃ x (fun h => h.elim out₁ out₂) out₃
    refine ⟨a,Or.inl (Or.inl ha),b,Or.inl (Or.inr hb),c,Or.inr hc,?_,?_,?_,xa,xb,xc⟩
    · intro h; exact sub₂ hb (h ▸ ha)
    · intro h; exact sub₃ hc (Or.inl (h ▸ ha))
    · intro h; exact sub₃ hc (Or.inr (h ▸ hb))

#check exists_threeDominating_six
#print axioms exists_threeDominating_six

end Erdos556External.SmallDominatingCore
