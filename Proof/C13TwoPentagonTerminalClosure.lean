module
import all C13CutAfterDeletion
import all C13TerminalPentagonSplice
import all C13RimCutContacts

/-! Christian Hissibini, private. A two-connected block cannot end in
two single-anchor pentagons joined by at most one cut edge when the
terminal remainder supplies the prescribed return paths. -/
namespace Erdos556External.C13TwoPentagonTerminalClosure

open RamseyC12 C12RostaFrame C12RostaRed C13ShortestOddRim
open C12ShortCircumference (relation)
open C13RimCutContacts (count)
open scoped BigOperators
set_option autoImplicit false

private theorem unique_cut {n : Nat} (G : Graph n) (P Q : Rim G 5) (narrow : count P Q ≤ 1)
    {a b u v : Fin 5} (first : (relation G).Adj (P.vertices a) (Q.vertices b))
    (second : (relation G).Adj (P.vertices u) (Q.vertices v)) : a=u ∧ b=v := by
  classical
  let S := (Finset.univ : Finset (Fin 5)).biUnion (fun i =>
    (touches Q (P.vertices i)).map ⟨fun j => (i,j),fun _ _ eq => congrArg Prod.snd eq⟩)
  have card : S.card = count P Q := by
    unfold S count
    rw [Finset.card_biUnion]
    · simp only [Finset.card_map]
    · intro i _ j _ different
      apply Finset.disjoint_left.mpr
      intro z hz hz'
      obtain ⟨v,_,e⟩ := Finset.mem_map.mp hz
      obtain ⟨w,_,f⟩ := Finset.mem_map.mp hz'
      exact different (congrArg Prod.fst (e.trans f.symm))
  have belongs {i j : Fin 5} (edge : (relation G).Adj (P.vertices i) (Q.vertices j)) :
      (i,j) ∈ S := Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_map.mpr
        ⟨j,(touches_iff Q _ _).mpr ((relation G).symmetric edge),rfl⟩⟩
  have same := Finset.card_le_one.mp (card.symm ▸ narrow) (a,b) (belongs first) (u,v) (belongs second)
  exact ⟨congrArg Prod.fst same,congrArg Prod.snd same⟩

private theorem exit_pentagon {n m : Nat} (G : Graph n) (P Q : Rim G 5) (F : Fin m ↪ Fin n)
    (two : (relation G).IsTwoConnected)
    (cover : ∀ v, v ∈ Set.range P.vertices ∨ v ∈ Set.range Q.vertices ∨ v ∈ Set.range F)
    (clean : Disjoint (Set.range P.vertices) (Set.range F))
    (anchor : Fin 5) (witness : Fin m)
    (only : ∀ i j, (relation G).Adj (P.vertices i) (F j) → i=anchor) :
    ∃ i j, i≠anchor ∧ (relation G).Adj (P.vertices i) (Q.vertices j) := by
  have fresh : RamseyC9.cycleStep anchor 1 ≠ anchor := by
    have all : ∀ a : Fin 5, RamseyC9.cycleStep a 1 ≠ a := by decide +kernel
    exact all anchor
  obtain ⟨a,b,inside,outside,aFresh,_,edge⟩ := C13CutAfterDeletion.crosses (relation G) two
    (Set.range P.vertices) (x:=P.vertices (RamseyC9.cycleStep anchor 1)) (y:=F witness)
    ⟨_,rfl⟩ (fun yes => Set.disjoint_left.mp clean yes ⟨witness,rfl⟩)
    (fun eq => fresh (P.vertices.injective eq))
    (fun eq => Set.disjoint_left.mp clean ⟨anchor,eq.symm⟩ ⟨witness,rfl⟩)
  obtain ⟨i,rfl⟩ := inside
  have ne : i≠anchor := fun h => aFresh (congrArg P.vertices h)
  rcases cover b with inner|⟨j,rfl⟩|⟨z,rfl⟩
  · exact (outside inner).elim
  · exact ⟨i,j,ne,edge⟩
  exact (ne (only i z edge)).elim

theorem excludes {n m : Nat} (G : Graph n) (P Q : Rim G 5) (F : Fin m ↪ Fin n)
    (two : (relation G).IsTwoConnected)
    (cover : ∀ v, v ∈ Set.range P.vertices ∨ v ∈ Set.range Q.vertices ∨ v ∈ Set.range F)
    (apart : Disjoint (Set.range P.vertices) (Set.range Q.vertices))
    (pClean : Disjoint (Set.range P.vertices) (Set.range F))
    (qClean : Disjoint (Set.range Q.vertices) (Set.range F)) (narrow : count P Q ≤ 1)
    (shortRoutes : ∀ {x y}, x≠y →
      C13TerminalPentagonAnchors.ReturnOptions (relation (G.induced F F.injective)) x y)
    (longRoutes : ∀ {x y : Fin m}, x≠y →
      (∀ l, 2≤l → l≤10 → l%2=0 → Nonempty ((relation (G.induced F F.injective)).SimplePath l x y)) ∨
      (∀ l, 5≤l → l≤9 → l%2=1 → Nonempty ((relation (G.induced F F.injective)).SimplePath l x y)))
    {x₀ x₁ y₀ y₁ : Fin m} (xDistinct : x₀≠x₁) (yDistinct : y₀≠y₁) {a₀ a₁ b₀ b₁ : Fin 5}
    (xFirst : (relation G).Adj (P.vertices a₀) (F x₀)) (xLast : (relation G).Adj (P.vertices a₁) (F x₁))
    (yFirst : (relation G).Adj (Q.vertices b₀) (F y₀)) (yLast : (relation G).Adj (Q.vertices b₁) (F y₁)) :
    G.ContainsCycle 13 := by
  by_contra avoids
  have pAnchor := C13TerminalPentagonAnchors.unique_anchor G P F pClean avoids shortRoutes xDistinct xFirst xLast
  have qAnchor := C13TerminalPentagonAnchors.unique_anchor G Q F qClean avoids shortRoutes yDistinct yFirst yLast
  obtain ⟨u,v,uNew,bridge⟩ := exit_pentagon G P Q F two cover pClean a₀ x₀ pAnchor
  have flipped (t : Fin n) : t ∈ Set.range Q.vertices ∨ t ∈ Set.range P.vertices ∨ t ∈ Set.range F := by
    rcases cover t with p|q|j
    · exact Or.inr (Or.inl p)
    · exact Or.inl q
    exact Or.inr (Or.inr j)
  obtain ⟨v',u',vNew,back⟩ := exit_pentagon G Q P F two flipped qClean b₀ y₀ qAnchor
  have vv : v=v' := (unique_cut G P Q narrow bridge ((relation G).symmetric back)).2
  have different : v≠b₀ := fun h => vNew (vv.symm.trans h)
  have finish {y : Fin m} (link : (relation G).Adj (Q.vertices b₀) (F y)) (diff : x₀≠y) :
      G.ContainsCycle 13 :=
    C13TerminalPentagonSplice.closes_with_one_cut G P Q F apart pClean qClean xFirst link bridge
      ((longRoutes diff).imp id (fun opposite => ⟨Or.inl uNew.symm,opposite⟩))
  by_cases xy : x₀=y₀
  · have sameAnchor := qAnchor b₁ y₁ yLast
    exact avoids (finish (sameAnchor ▸ yLast) (fun eq => yDistinct (xy.symm.trans eq)))
  exact avoids (finish yFirst xy)

#print axioms excludes
end Erdos556External.C13TwoPentagonTerminalClosure
