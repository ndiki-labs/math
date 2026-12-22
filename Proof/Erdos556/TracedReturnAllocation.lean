module
import all Erdos556.IndexedPairReservations
import all Erdos556.AnchorAllocation

/-! Private #556, Christian Hissibini.
Allocate the actual opened order: preserve old fixed anchors on retained
steps, give precedence to the three fresh replacement anchors, then recruit
all remaining strong anchors simultaneously. No global distinct reservation
on the unused 3(g-1) pivot catalogue is assumed.
-/
namespace Erdos556.TracedReturnAllocation

open OddWindows OddReturn TracedOpening IndexedPairReservations

theorem return_from_traced_order {N q g : Nat}
    (colour : EdgeColouring N) (c : Fin 3)
    (inside : Path (fun x y => colour x y=c) q) (W : Fin g → Fin N)
    (old : Fin N → Fin N → Prop) (a b z before after : Fin N)
    (order : Path (Trace old a b z before after) g)
    (positiveG : 0 < g) (positiveQ : 0 < q)
    (inFamily : ∀ i, ∃ j, order.vertex i=W j)
    (witnessFresh : ∀ i j, inside.vertex i ≠ order.vertex j)
    (choices : Fin (g-1) → List (Fin N))
    (choicesDistinct : ∀ i, (choices i).Nodup)
    (common : ∀ i x, x ∈ choices i →
      colour (order.vertex ⟨i.val, by omega⟩) x=c ∧
      colour x (order.vertex ⟨i.val+1, by omega⟩)=c)
    (outsideWitnesses : ∀ i x, x ∈ choices i → ∀ j, order.vertex j ≠ x)
    (oldFixed : Fin (g-1) → Option (Fin N))
    (oldDistinct : ∀ i j x, oldFixed i=some x → oldFixed j=some x → i=j)
    (oldMember : ∀ i x, oldFixed i=some x → x ∈ choices i)
    (oldFresh : ∀ i x, oldFixed i=some x → ∀ j, inside.vertex j ≠ x)
    (enoughRetained : ∀ i,
      (old (order.vertex ⟨i.val, by omega⟩) (order.vertex ⟨i.val+1, by omega⟩) ∨
       old (order.vertex ⟨i.val+1, by omega⟩) (order.vertex ⟨i.val, by omega⟩)) →
      oldFixed i=none → q+(g-1) ≤ (choices i).length)
    (first second bypass : Fin N)
    (differentFS : first ≠ second) (differentFB : first ≠ bypass)
    (differentSB : second ≠ bypass)
    (newNotOld : ∀ i, oldFixed i ≠ some first ∧ oldFixed i ≠ some second ∧
      oldFixed i ≠ some bypass)
    (firstMember : ∀ i, Pair a z (order.vertex ⟨i.val, by omega⟩)
      (order.vertex ⟨i.val+1, by omega⟩) → first ∈ choices i)
    (secondMember : ∀ i, Pair z b (order.vertex ⟨i.val, by omega⟩)
      (order.vertex ⟨i.val+1, by omega⟩) → second ∈ choices i)
    (bypassMember : ∀ i, Pair before after (order.vertex ⟨i.val, by omega⟩)
      (order.vertex ⟨i.val+1, by omega⟩) → bypass ∈ choices i)
    (firstFresh : ∀ j, inside.vertex j ≠ first)
    (secondFresh : ∀ j, inside.vertex j ≠ second)
    (bypassFresh : ∀ j, inside.vertex j ≠ bypass)
    (exit : colour (inside.vertex ⟨q-1, by omega⟩) (order.vertex ⟨0, positiveG⟩)=c)
    (enter : colour (order.vertex ⟨g-1, by omega⟩) (inside.vertex ⟨0, positiveQ⟩)=c) :
    Nonempty (ReturnFor colour c inside W) := by
  let fixed1 := fixOnPair order a z first oldFixed
  let fixed2 := fixOnPair order z b second fixed1
  let fixed3 := fixOnPair order before after bypass fixed2
  have distinct1 := fix_distinct order a z first oldFixed oldDistinct (fun i => (newNotOld i).1)
  have freshSecond : ∀ i, fixed1 i ≠ some second := by
    intro i h
    rcases fix_range order a z first oldFixed i second h with equal | oldH
    · exact differentFS equal.symm
    · exact (newNotOld i).2.1 oldH
  have distinct2 := fix_distinct order z b second fixed1 distinct1 freshSecond
  have freshBypass : ∀ i, fixed2 i ≠ some bypass := by
    intro i h
    rcases fix_range order z b second fixed1 i bypass h with equal | h'
    · exact differentSB equal.symm
    · rcases fix_range order a z first oldFixed i bypass h' with equal | oldH
      · exact differentFB equal.symm
      · exact (newNotOld i).2.2 oldH
  have distinct3 := fix_distinct order before after bypass fixed2 distinct2 freshBypass
  have member1 := fix_member order a z first oldFixed choices oldMember firstMember
  have member2 := fix_member order z b second fixed1 choices member1 secondMember
  have member3 := fix_member order before after bypass fixed2 choices member2 bypassMember
  have fresh1 := fix_fresh order a z first oldFixed inside.vertex oldFresh firstFresh
  have fresh2 := fix_fresh order z b second fixed1 inside.vertex fresh1 secondFresh
  have fresh3 := fix_fresh order before after bypass fixed2 inside.vertex fresh2 bypassFresh
  have enough : ∀ i, fixed3 i=none → q+(g-1) ≤ (choices i).length := by
    intro i h
    have h3 := fix_none order before after bypass fixed2 i h
    have h2 := fix_none order z b second fixed1 i h3.1
    have h1 := fix_none order a z first oldFixed i h2.1
    rcases order.step i with retained | firstPair | secondPair | bypassPair
    · exact enoughRetained i retained h1.1
    · exact False.elim (h1.2 firstPair)
    · exact False.elim (h2.2 secondPair)
    · exact False.elim (h3.2 bypassPair)
  obtain ⟨back, _⟩ := AnchorAllocation.realizeReturnWithFixed colour c inside W order.vertex
    positiveG positiveQ order.injective inFamily witnessFresh choices fixed3
    choicesDistinct distinct3 member3 fresh3 enough common outsideWitnesses exit enter
  exact ⟨back⟩

end Erdos556.TracedReturnAllocation
