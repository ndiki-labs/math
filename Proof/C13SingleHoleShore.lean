module
import all C13AugmentedCleanShores
import all C13StableClosesNineteen
import all Erdos556External.CliqueKernelClosure

/-! Christian Hissibini, private. Each augmented shore has a genuine
two-colour instance of order nineteen with at most one missing edge. -/
namespace Erdos556External.C13SingleHoleShore

open Erdos556 RamseyC9
open C13LongChordHole (isEdge)
open scoped Classical
set_option autoImplicit false

structure Shore (colour : Erdos556.EdgeColouring 49) (red green : Fin 3)
    (base auxiliary : Finset (Fin 49)) where
  vertex : Fin 19 ↪ Fin 49
  within : ∀ i,vertex i∈base∪auxiliary
  a : Fin 19
  b : Fin 19
  palette : ∀ i j,i≠j → ¬isEdge a b i j →
    colour (vertex i) (vertex j)=red ∨ colour (vertex i) (vertex j)=green

theorem recruit (colour : Erdos556.EdgeColouring 49) (symm : ∀ u v,colour u v=colour v u)
    (red green blue : Fin 3) (rg : red≠green) (rb : red≠blue) (gb : green≠blue)
    (base auxiliary : Finset (Fin 49)) (order : (base∪auxiliary).card=19)
    (small : auxiliary.card≤2)
    (clear : ∀ x∈base,∀ y∈base∪auxiliary,¬(colourGraph colour symm blue).Adj x y) :
    Nonempty (Shore colour red green base auxiliary) := by
  classical
  let S := base∪auxiliary
  let G := colourGraph colour symm blue
  have size : Fintype.card ↥S=19 := by rw [Fintype.card_coe];exact order
  let e := (finCongr size).symm.trans (Fintype.equivFin ↥S).symm
  let label : Fin 19↪Fin 49 := ⟨Subtype.val ∘ e,Subtype.val_injective.comp e.injective⟩
  have within (i : Fin 19) : label i∈base∪auxiliary := (e i).property
  have paint (i j : Fin 19) (ne : i≠j) (notBlue : ¬G.Adj (label i) (label j)) :
      colour (label i) (label j)=red ∨ colour (label i) (label j)=green := by
    rcases CliqueKernelClosure.colour_palette red green blue (colour (label i) (label j)) rg rb gb with h|h|h
    · exact Or.inl h
    · exact Or.inr h
    exact (notBlue ⟨fun eq=>ne (label.injective eq),h⟩).elim
  by_cases noBlue : ∀ i j,¬G.Adj (label i) (label j)
  · exact ⟨⟨label,within,0,0,fun i j ne _=>paint i j ne (noBlue i j)⟩⟩
  push Not at noBlue
  obtain ⟨a,b,edge⟩ := noBlue
  have isAux {i j : Fin 19} (found : G.Adj (label i) (label j)) : label i∈auxiliary ∧ label j∈auxiliary := by
    refine ⟨?_,?_⟩
    · rcases Finset.mem_union.mp (within i) with physical|aux
      · exact (clear _ physical _ (within j) found).elim
      exact aux
    rcases Finset.mem_union.mp (within j) with physical|aux
    · exact (clear _ physical _ (within i) (G.symmetric found)).elim
    exact aux
  have only : auxiliary={label a,label b} := by
    obtain ⟨ha,hb⟩ := isAux edge
    have included : ({label a,label b} : Finset (Fin 49))⊆auxiliary := by
      intro x mem
      rcases Finset.mem_insert.mp mem with rfl|last
      · exact ha
      exact (Finset.mem_singleton.mp last).symm ▸ hb
    have different : label a≠label b := edge.1
    have count : ({label a,label b} : Finset (Fin 49)).card=2 := by simp [different]
    exact (Finset.eq_of_subset_of_card_le included (by rw [count];exact small)).symm
  refine ⟨⟨label,within,a,b,?_⟩⟩
  intro i j ne notHole
  apply paint i j ne
  intro found
  obtain ⟨hi,hj⟩ := isAux found
  rw [only] at hi hj
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi hj
  apply notHole
  rcases hi with h|h <;> rcases hj with k|k
  · exact (ne (label.injective (h.trans k.symm))).elim
  · exact Or.inl ⟨label.injective h.symm,label.injective k.symm⟩
  · exact Or.inr ⟨label.injective k.symm,label.injective h.symm⟩
  exact (ne (label.injective (h.trans k.symm))).elim

theorem cycle14 (stability : C13StableClosesNineteen.Stability)
    (colour : Erdos556.EdgeColouring 49) (symm : ∀ u v,colour u v=colour v u)
    (red green : Fin 3) (different : red≠green) (no13 : ¬MonochromaticCycle 13 colour)
    {base aux : Finset (Fin 49)} (S : Shore colour red green base aux) :
    ∃ (c : Fin 3) (cycle : Fin 14↪Fin 19), (c=red ∨ c=green) ∧
      ∀ i,colour (S.vertex (cycle i)) (S.vertex (cycle (Erdos556.next i)))=c := by
  let paint : Erdos556.EdgeColouring 19 := fun i j=>colour (S.vertex i) (S.vertex j)
  have avoid : ¬MonochromaticCycle 13 paint := by
    rintro ⟨f,once,c,links⟩
    exact no13 ⟨S.vertex ∘ f,S.vertex.injective.comp once,c,links⟩
  obtain ⟨p,once,c,links⟩ := C13StableClosesNineteen.cycle stability paint
    (fun i j=>symm (S.vertex i) (S.vertex j)) red green different S.a S.b S.palette avoid
  have admissible : ∃ i : Fin 14,¬isEdge S.a S.b (p i) (p (Erdos556.next i)) := by
    by_contra all
    have h (i : Fin 14) := not_not.mp (not_exists.mp all i)
    have ne : (0 : Fin 14)≠Erdos556.next (1 : Fin 14) := by decide
    have mid : Erdos556.next (0 : Fin 14)=1 := by decide
    have first := h 0
    rw [mid] at first
    have second := h 1
    rcases first with ⟨a,b⟩|⟨a,b⟩ <;> rcases second with ⟨d,e⟩|⟨d,e⟩
    · exact (by decide : (0 : Fin 14)≠1) (once (a.symm.trans d))
    · exact ne (once (a.symm.trans d))
    · exact ne (once (b.symm.trans e))
    exact (by decide : (0 : Fin 14)≠1) (once (b.symm.trans e))
  obtain ⟨i,ordinary⟩ := admissible
  have pair := S.palette (p i) (p (Erdos556.next i)) (fun eq=>Erdos556.next_ne (by decide : 2≤14) i (once eq)) ordinary
  have atEdge : colour (S.vertex (p i)) (S.vertex (p (Erdos556.next i)))=c := links i
  refine ⟨c,⟨p,once⟩,?_,?_⟩
  · simpa only [atEdge] using pair
  exact links

#print axioms recruit
#print axioms cycle14
end Erdos556External.C13SingleHoleShore
