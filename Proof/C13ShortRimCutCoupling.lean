module
import all C13MixedCutOptions
import all C13HeptagonCutOptions
import all C13SevenEightPentagonCuts

/-! Christian Hissibini, private. A strong cut and a different
intermediate cut at the same physical short rim yield an actual C13. -/
namespace Erdos556External.C13ShortRimCutCoupling

open RamseyC12 C12RostaFrame C13ShortestOddRim
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384

private theorem different_edges {k : Nat} (I J : Finset (Fin k))
    (large : 2≤I.card) (nonempty : 1≤J.card) : ∃ i∈I,∃ j∈J,i≠j := by
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (by omega : 0<J.card)
  obtain ⟨a,ha,b,hb,ab⟩ := Finset.one_lt_card.mp (by omega : 1<I.card)
  by_cases eq : a=j
  · exact ⟨b,hb,j,hj,fun bad=>ab (eq.trans bad.symm)⟩
  exact ⟨a,ha,j,hj,eq⟩

structure FiveOptions {n : Nat} {G : Graph n} (P : Rim G 5) (external : Set (Fin n)) where
  indices : Finset (Fin 5)
  usable : ∀ i∈indices,∃ A : C13TwoPentagonEars.Ear P i,Set.range A.inside⊆external

structure SevenOptions {n : Nat} {G : Graph n} (P : Rim G 7) (external : Set (Fin n)) (width : Nat) where
  indices : Finset (Fin 7)
  usable : ∀ i∈indices,∃ A : C13HeptagonTwoEars.Ear P i width,∃ B : C13HeptagonTwoEars.Ear P i 3,
    Set.range A.inside⊆external ∧ Set.range B.inside⊆external

theorem five {n : Nat} (G : Graph n) (P : Rim G 5) {X Y : Set (Fin n)}
    (L : FiveOptions P X) (R : FiveOptions P Y)
    (left : 2≤L.indices.card) (right : 1≤R.indices.card)
    (freshX : Disjoint (Set.range P.vertices) X) (freshY : Disjoint (Set.range P.vertices) Y)
    (apart : Disjoint X Y) : G.ContainsCycle 13 := by
  obtain ⟨i,hi,j,hj,different⟩ := different_edges L.indices R.indices left right
  obtain ⟨A,hA⟩ := L.usable i hi
  obtain ⟨B,hB⟩ := R.usable j hj
  exact C13TwoPentagonEars.closes G P different A B
    (freshX.mono_right hA) (freshY.mono_right hB) (apart.mono hA hB)

theorem seven {n : Nat} (G : Graph n) (P : Rim G 7) {X Y : Set (Fin n)} {a b : Nat}
    (L : SevenOptions P X a) (R : SevenOptions P Y b)
    (leftWidth : a=1 ∨ a=2) (rightWidth : b=1 ∨ b=2)
    (left : 2≤L.indices.card) (right : 1≤R.indices.card)
    (freshX : Disjoint (Set.range P.vertices) X) (freshY : Disjoint (Set.range P.vertices) Y)
    (apart : Disjoint X Y) : G.ContainsCycle 13 := by
  obtain ⟨i,hi,j,hj,different⟩ := different_edges L.indices R.indices left right
  obtain ⟨A,A',hA,hA'⟩ := L.usable i hi
  obtain ⟨B,B',hB,hB'⟩ := R.usable j hj
  rcases leftWidth with eq|eq
  · subst a
    exact C13HeptagonTwoEars.closes_three_five G P different A B'
      (freshX.mono_right hA) (freshY.mono_right hB') (apart.mono hA hB')
  rcases rightWidth with other|other
  · subst b
    exact C13HeptagonTwoEars.closes_three_five G P different.symm B A'
      (freshY.mono_right hB) (freshX.mono_right hA') (apart.symm.mono hB hA')
  subst a
  subst b
  exact C13HeptagonTwoEars.closes_four_four G P different A B
    (freshX.mono_right hA) (freshY.mono_right hB) (apart.mono hA hB)

theorem five_five {n : Nat} (G : Graph n) (P Q : Rim G 5) (short : MissingShorterOdd G 5)
    (apart : Disjoint (Set.range P.vertices) (Set.range Q.vertices)) :
    ∃ O : FiveOptions P (Set.range Q.vertices),
      (7≤C13RimCutContacts.count P Q → 1≤O.indices.card) ∧
      (8≤C13RimCutContacts.count P Q → 2≤O.indices.card) := by
  obtain ⟨I,one,two,choose⟩ := C13SevenEightPentagonCuts.options_in_graph G P Q short apart
  have count : C13RimCutContacts.count P Q=C13PentagonCutMatching.count P Q := by
    rw [←C13RimCutContacts.cut,C13PartitionEdgeLedger.rim_cross]
  rw [←count] at one two
  exact ⟨⟨I,choose⟩,one,two⟩

theorem five_seven {n : Nat} (G : Graph n) (P : Rim G 5) (H : Rim G 7) (tri : ¬G.ContainsCycle 3) :
    ∃ O : FiveOptions P (Set.range H.vertices),
      (10≤C13RimCutContacts.count P H → 1≤O.indices.card) ∧
      (11≤C13RimCutContacts.count P H → 2≤O.indices.card) := by
  obtain ⟨I,one,two,choose⟩ := C13MixedCutOptions.on_pentagon G P H tri
  exact ⟨⟨I,choose⟩,one,two⟩

theorem seven_five {n : Nat} (G : Graph n) (P : Rim G 7) (H : Rim G 5) (tri : ¬G.ContainsCycle 3) :
    ∃ O : SevenOptions P (Set.range H.vertices) 2,
      (10≤C13RimCutContacts.count P H → 1≤O.indices.card) ∧
      (11≤C13RimCutContacts.count P H → 2≤O.indices.card) := by
  obtain ⟨I,one,two,choose⟩ := C13MixedCutOptions.on_heptagon G H P tri
  exact ⟨⟨I,choose⟩,one,two⟩

def transportRim {n m k : Nat} (G : Graph n) (f : Fin m ↪ Fin n)
    (P : Rim (G.induced f f.injective) k) : Rim G k :=
  ⟨P.vertices.trans f,fun a b step=>P.follows a b step⟩

private def transportEar {n m w : Nat} (G : Graph n) (f : Fin m ↪ Fin n)
    {P : Rim (G.induced f f.injective) 7} {i : Fin 7} (A : C13HeptagonTwoEars.Ear P i w) :
    C13HeptagonTwoEars.Ear (transportRim G f P) i w :=
  ⟨A.inside.trans f,A.starts,A.follows,A.finishes⟩

theorem transport_cut {n m k l : Nat} (G : Graph n) (f : Fin m ↪ Fin n)
    (P : Rim (G.induced f f.injective) k) (Q : Rim (G.induced f f.injective) l) :
    C13RimCutContacts.count (transportRim G f P) (transportRim G f Q)=C13RimCutContacts.count P Q := by
  unfold C13RimCutContacts.count
  apply Finset.sum_congr rfl
  intro i _
  rfl

theorem seven_seven {n m : Nat} (G : Graph n) (f : Fin m ↪ Fin n)
    (P Q : Rim (G.induced f f.injective) 7) (short : MissingShorterOdd (G.induced f f.injective) 7)
    (apart : Disjoint (Set.range P.vertices) (Set.range Q.vertices)) :
    ∃ O : SevenOptions (transportRim G f P) (Set.range (transportRim G f Q).vertices) 1,
      (11≤C13RimCutContacts.count (transportRim G f P) (transportRim G f Q) → 1≤O.indices.card) ∧
      (12≤C13RimCutContacts.count (transportRim G f P) (transportRim G f Q) → 2≤O.indices.card) := by
  obtain ⟨I,one,three,choose⟩ := C13HeptagonCutOptions.recruit _ P Q short apart
  have fit (i : Fin 7) {w : Nat} (A : C13HeptagonTwoEars.Ear P i w)
      (sub : Set.range A.inside⊆Set.range Q.vertices) :
      Set.range (transportEar G f A).inside⊆Set.range (transportRim G f Q).vertices := by
    intro x hx
    obtain ⟨j,eq⟩ := hx
    obtain ⟨s,same⟩ := sub ⟨j,rfl⟩
    exact ⟨s,(congrArg f same).trans eq⟩
  have use (i : Fin 7) (hi : i∈I) : ∃ A : C13HeptagonTwoEars.Ear (transportRim G f P) i 1,
      ∃ B : C13HeptagonTwoEars.Ear (transportRim G f P) i 3,
      Set.range A.inside⊆Set.range (transportRim G f Q).vertices ∧
      Set.range B.inside⊆Set.range (transportRim G f Q).vertices := by
    obtain ⟨A,B,hA,hB⟩ := choose i hi
    exact ⟨transportEar G f A,transportEar G f B,fit i A hA,fit i B hB⟩
  refine ⟨⟨I,use⟩,?_,?_⟩
  · rw [transport_cut]
    exact one
  · rw [transport_cut]
    intro strong
    exact (by decide : 2≤3).trans (three strong)

#print axioms five
#print axioms seven
#print axioms seven_seven
end Erdos556External.C13ShortRimCutCoupling
