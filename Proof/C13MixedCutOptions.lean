module
import all C13RimCutContacts
import all C13MixedRimRows5To7
import all C13MixedRimRows7To5

/-! Christian Hissibini, private. Recruit actual five-edge ears on the
pentagon and actual four- and five-edge ears on the heptagon. -/
namespace Erdos556External.C13MixedCutOptions

open RamseyC12 C12RostaFrame C12RostaRed C13ShortestOddRim
open C13RimCutContacts (count)
open RamseyC9 (cycleStep)
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384

theorem on_pentagon {n : Nat} (G : Graph n) (P : Rim G 5) (H : Rim G 7)
    (tri : ¬G.ContainsCycle 3) :
    ∃ I : Finset (Fin 5),(10≤count P H → 1≤I.card) ∧ (11≤count P H → 2≤I.card) ∧
      ∀ i∈I,∃ E : C13TwoPentagonEars.Ear P i,Set.range E.inside⊆Set.range H.vertices := by
  classical
  let T (i : Fin 5) := touches H (P.vertices i)
  have coded (i : Fin 5) : ∃ tag : Fin 29,C13MixedRimRows5To7.row tag=T i :=
    C13MixedRimRows5To7.cover (T i) (C13RimCutContacts.independent G H _ tri)
  choose labels same using coded
  have apart (i : Fin 5) : Disjoint (C13MixedRimRows5To7.row (labels i))
      (C13MixedRimRows5To7.row (labels (cycleStep i 1))) := by
    rw [same,same]
    exact C13RimCutContacts.separate G P H tri i
  have exactCount : (∑ i,(C13MixedRimRows5To7.row (labels i)).card)=count P H := by
    unfold count
    exact Finset.sum_congr rfl (fun i _=>congrArg Finset.card (same i))
  obtain ⟨one,two⟩ := C13MixedRimRows5To7.bounds labels apart
  rw [exactCount] at one two
  refine ⟨C13MixedRimRows5To7.usable labels,one,two,?_⟩
  intro i hi
  obtain ⟨a,ha,b,hb,turn⟩ := (Finset.mem_filter.mp hi).2
  rw [same] at ha hb
  exact C13RimAnchoredEars.on_pentagon G P H (by decide) i ha hb turn

theorem on_heptagon {n : Nat} (G : Graph n) (P : Rim G 5) (H : Rim G 7)
    (tri : ¬G.ContainsCycle 3) :
    ∃ I : Finset (Fin 7),(10≤count H P → 1≤I.card) ∧ (11≤count H P → 2≤I.card) ∧
      ∀ i∈I,∃ A : C13HeptagonTwoEars.Ear H i 2,∃ B : C13HeptagonTwoEars.Ear H i 3,
        Set.range A.inside⊆Set.range P.vertices ∧ Set.range B.inside⊆Set.range P.vertices := by
  classical
  let T (i : Fin 7) := touches P (H.vertices i)
  have coded (i : Fin 7) : ∃ tag : Fin 11,C13MixedRimRows7To5.row tag=T i :=
    C13MixedRimRows7To5.cover (T i) (C13RimCutContacts.independent G P _ tri)
  choose labels same using coded
  have apart (i : Fin 7) : Disjoint (C13MixedRimRows7To5.row (labels i))
      (C13MixedRimRows7To5.row (labels (cycleStep i 1))) := by
    rw [same,same]
    exact C13RimCutContacts.separate G H P tri i
  have exactCount : (∑ i,(C13MixedRimRows7To5.row (labels i)).card)=count H P := by
    unfold count
    exact Finset.sum_congr rfl (fun i _=>congrArg Finset.card (same i))
  obtain ⟨one,two⟩ := C13MixedRimRows7To5.bounds labels apart
  rw [exactCount] at one two
  refine ⟨C13MixedRimRows7To5.usable labels,one,two,?_⟩
  intro i hi
  obtain ⟨a,ha,b,hb,turn⟩ := (Finset.mem_filter.mp hi).2
  rw [same] at ha hb
  have swapped : ∀ x y : Fin 5,(cycleStep x 2=y ∨ cycleStep y 2=x) →
      cycleStep x 3=y ∨ cycleStep y 3=x := by decide +kernel
  obtain ⟨A,hA⟩ := C13RimAnchoredEars.on_heptagon G H P (by decide) i ha hb turn
  obtain ⟨B,hB⟩ := C13RimAnchoredEars.on_heptagon G H P (by decide) i ha hb (swapped a b turn)
  exact ⟨A,B,hA,hB⟩

theorem cap {n : Nat} (G : Graph n) (P : Rim G 5) (H : Rim G 7)
    (short : MissingShorterOdd G 5) (apart : Disjoint (Set.range P.vertices) (Set.range H.vertices)) :
    count P H≤14 := by
  rw [C13RimCutContacts.symmetric]
  unfold count
  have bound := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin 7))) (fun i _=>
    at_most_two_contacts G P (by decide) (by decide) short (H.vertices i)
      (fun j eq=>Set.disjoint_left.mp apart ⟨j,eq⟩ ⟨i,rfl⟩))
  simpa using bound

#print axioms on_pentagon
#print axioms on_heptagon
#print axioms cap
end Erdos556External.C13MixedCutOptions
