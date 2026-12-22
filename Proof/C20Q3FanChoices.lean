module
import all C20Q3FanData

namespace Erdos556External.C20Q3FanChoices
open Odd35LocalRoute Odd31ThreeFanData Odd34FanData C36ThreeFanData C20Q3FanData
open C22FourSparseData (Rule)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def directCatalog : List (List (Fin 7)) := [[0, 6, 1, 2, 3], [0, 1, 2, 6, 3], [0, 4, 6, 5, 3], [0, 6, 4, 1, 2, 3], [0, 2, 1, 6, 3], [0, 6, 4, 2, 3], [0, 6, 2, 1, 3], [0, 1, 4, 6, 3], [0, 6, 4, 5, 3], [0, 6, 5, 4, 3], [0, 1, 2, 4, 6, 3], [0, 1, 6, 5, 3], [0, 5, 6, 2, 3], [0, 5, 4, 6, 3], [0, 1, 2, 5, 6, 3], [0, 6, 5, 1, 2, 3], [0, 4, 5, 6, 3], [0, 4, 2, 1, 6, 3], [0, 4, 6, 2, 3], [0, 6, 5, 2, 3], [0, 1, 6, 4, 3], [0, 6, 2, 1, 4, 3], [0, 1, 5, 6, 3]]
private def paidCatalog : List Rule := [
  ⟨[(0,1), (0,4), (0,5), (0,6), (1,2), (2,3), (3,4), (3,5)],[1, 2, 4, 5, 6],[1, 2, 3, 4, 0, 5],[((1,2),[some 0, some 1, none, some 2, some 3]), ((1,4),[some 0, some 1, none, some 4, some 3]), ((1,5),[some 0, some 1, none, some 5, some 3]), ((1,6),[some 0, some 6, none, some 1, some 2, some 3]), ((2,4),[some 0, some 1, some 2, none, some 4, some 3]), ((2,5),[some 0, some 1, some 2, none, some 5, some 3]), ((2,6),[some 0, some 6, none, some 2, some 3]), ((4,5),[some 0, some 4, none, some 5, some 3]), ((4,6),[some 0, some 6, none, some 4, some 3]), ((5,6),[some 0, some 6, none, some 5, some 3])]⟩,
  ⟨[(0,1), (0,4), (0,5), (1,2), (2,3), (3,4), (3,5), (3,6)],[1, 2, 4, 5, 6],[1, 2, 3, 4, 0, 5],[((1,2),[some 0, some 1, none, some 2, some 3]), ((1,4),[some 0, some 1, none, some 4, some 3]), ((1,5),[some 0, some 1, none, some 5, some 3]), ((1,6),[some 0, some 1, none, some 6, some 3]), ((2,4),[some 0, some 1, some 2, none, some 4, some 3]), ((2,5),[some 0, some 1, some 2, none, some 5, some 3]), ((2,6),[some 0, some 1, some 2, none, some 6, some 3]), ((4,5),[some 0, some 4, none, some 5, some 3]), ((4,6),[some 0, some 4, none, some 6, some 3]), ((5,6),[some 0, some 5, none, some 6, some 3])]⟩,
  ⟨[(0,1), (0,6), (1,2), (1,4), (2,3), (3,4), (3,5)],[1, 2, 4, 5, 6],[2, 1, 4, 3, 5],[((1,2),[some 0, some 1, none, some 2, some 3]), ((1,4),[some 0, some 1, none, some 4, some 3]), ((1,5),[some 0, some 1, none, some 5, some 3]), ((1,6),[some 0, some 6, none, some 1, some 2, some 3]), ((2,4),[some 0, some 1, some 2, none, some 4, some 3]), ((2,5),[some 0, some 1, some 2, none, some 5, some 3]), ((2,6),[some 0, some 6, none, some 2, some 3]), ((4,5),[some 0, some 1, some 4, none, some 5, some 3]), ((4,6),[some 0, some 6, none, some 4, some 3]), ((5,6),[some 0, some 6, none, some 5, some 3])]⟩,
  ⟨[(0,1), (0,4), (0,5), (0,6), (1,2), (2,3), (2,4), (3,5)],[1, 2, 4, 5, 6],[1, 2, 4, 0, 5],[((1,2),[some 0, some 1, none, some 2, some 3]), ((1,4),[some 0, some 1, none, some 4, some 2, some 3]), ((1,5),[some 0, some 1, none, some 5, some 3]), ((1,6),[some 0, some 6, none, some 1, some 2, some 3]), ((2,4),[some 0, some 4, none, some 2, some 3]), ((2,5),[some 0, some 1, some 2, none, some 5, some 3]), ((2,6),[some 0, some 6, none, some 2, some 3]), ((4,5),[some 0, some 4, none, some 5, some 3]), ((4,6),[some 0, some 6, none, some 4, some 2, some 3]), ((5,6),[some 0, some 6, none, some 5, some 3])]⟩,
  ⟨[(0,1), (0,4), (0,5), (1,2), (2,3), (2,4), (2,5)],[1, 2, 3, 4, 5],[1, 0, 4, 2, 3],[((1,2),[some 0, some 1, none, some 2, some 3]), ((1,3),[some 0, some 4, some 2, some 1, none, some 3]), ((1,4),[some 0, some 1, none, some 4, some 2, some 3]), ((1,5),[some 0, some 1, none, some 5, some 2, some 3]), ((2,3),[some 0, some 1, some 2, none, some 3]), ((2,4),[some 0, some 4, none, some 2, some 3]), ((2,5),[some 0, some 5, none, some 2, some 3]), ((3,4),[some 0, some 1, some 2, some 4, none, some 3]), ((3,5),[some 0, some 1, some 2, some 5, none, some 3]), ((4,5),[some 0, some 4, none, some 5, some 2, some 3])]⟩,
  ⟨[(0,1), (0,5), (1,2), (1,4), (2,3), (3,4), (3,5), (3,6)],[1, 2, 4, 5, 6],[2, 1, 4, 3, 5],[((1,2),[some 0, some 1, none, some 2, some 3]), ((1,4),[some 0, some 1, none, some 4, some 3]), ((1,5),[some 0, some 1, none, some 5, some 3]), ((1,6),[some 0, some 1, none, some 6, some 3]), ((2,4),[some 0, some 1, some 2, none, some 4, some 3]), ((2,5),[some 0, some 1, some 2, none, some 5, some 3]), ((2,6),[some 0, some 1, some 2, none, some 6, some 3]), ((4,5),[some 0, some 1, some 4, none, some 5, some 3]), ((4,6),[some 0, some 1, some 4, none, some 6, some 3]), ((5,6),[some 0, some 5, none, some 6, some 3])]⟩,
  ⟨[(0,1), (1,2), (1,4), (1,5), (2,3), (3,4), (3,5)],[0, 1, 2, 4, 5],[0, 1, 2, 3, 4],[((0,1),[some 0, none, some 1, some 2, some 3]), ((0,2),[some 0, none, some 2, some 1, some 4, some 3]), ((0,4),[some 0, none, some 4, some 1, some 2, some 3]), ((0,5),[some 0, none, some 5, some 1, some 2, some 3]), ((1,2),[some 0, some 1, none, some 2, some 3]), ((1,4),[some 0, some 1, none, some 4, some 3]), ((1,5),[some 0, some 1, none, some 5, some 3]), ((2,4),[some 0, some 1, some 2, none, some 4, some 3]), ((2,5),[some 0, some 1, some 2, none, some 5, some 3]), ((4,5),[some 0, some 1, some 4, none, some 5, some 3])]⟩,
  ⟨[(0,1), (0,4), (0,5), (1,2), (2,3), (2,4), (3,5), (3,6)],[1, 2, 4, 5, 6],[1, 2, 4, 0, 5],[((1,2),[some 0, some 1, none, some 2, some 3]), ((1,4),[some 0, some 1, none, some 4, some 2, some 3]), ((1,5),[some 0, some 1, none, some 5, some 3]), ((1,6),[some 0, some 1, none, some 6, some 3]), ((2,4),[some 0, some 4, none, some 2, some 3]), ((2,5),[some 0, some 1, some 2, none, some 5, some 3]), ((2,6),[some 0, some 1, some 2, none, some 6, some 3]), ((4,5),[some 0, some 4, none, some 5, some 3]), ((4,6),[some 0, some 4, none, some 6, some 3]), ((5,6),[some 0, some 5, none, some 6, some 3])]⟩
]

private def found (M : Model) : Prop :=
  (∃ order∈directCatalog,Direct M order) ∨ (∃ R∈paidCatalog,Fits M R)

private instance (M : Model) : Decidable (found M) := by unfold found; infer_instance

private def checks (E : Edges) : Bool :=
  (List.finRange 7).all fun n=>
    (Odd35StockSets.enumerate n.val (List.finRange 6)).all fun row =>
      decide (0∈row.toFinset ∨ 3∈row.toFinset → found ⟨E,row.toFinset⟩)

private theorem verified : (paidCatalog.all fun R=>decide (Verified R))=true := by decide +kernel

private theorem ofChecked (E : Edges) (h : checks E=true) : Choice E := by
  right
  intro F hit
  have small := F.card_le_univ
  rw [Fintype.card_fin] at small
  obtain ⟨row,inEnum,eq⟩ := Odd35StockSets.covers F.card (List.finRange 6) F rfl
    (fun i _=>List.mem_finRange i)
  let n : Fin 7 := ⟨F.card,by omega⟩
  have valid := List.all_eq_true.mp h n (List.mem_finRange n)
  have matchRow := of_decide_eq_true (List.all_eq_true.mp valid row inEnum)
  rw [eq] at matchRow
  rcases matchRow hit with ⟨order,_,r⟩|⟨R,inCat,fit⟩
  · exact .inl ⟨order,r⟩
  exact .inr ⟨R,of_decide_eq_true (List.all_eq_true.mp verified R inCat),fit⟩

theorem choose (mode : Fin 3) (a b c d : Bool) : Choice (routeEdges mode a b c d) := by
  fin_cases mode <;> cases a <;> cases b <;> cases c <;> cases d
  · exact ofChecked _ (by decide +kernel)
  · exact Or.inl ⟨[0, 4, 5, 2, 3],by decide +kernel⟩
  · exact ofChecked _ (by decide +kernel)
  · exact Or.inl ⟨[0, 4, 5, 2, 3],by decide +kernel⟩
  · exact Or.inl ⟨[0, 4, 2, 1, 3],by decide +kernel⟩
  · exact Or.inl ⟨[0, 4, 2, 1, 3],by decide +kernel⟩
  · exact Or.inl ⟨[0, 4, 2, 1, 3],by decide +kernel⟩
  · exact Or.inl ⟨[0, 4, 2, 1, 3],by decide +kernel⟩
  · exact ofChecked _ (by decide +kernel)
  · exact Or.inl ⟨[0, 4, 5, 2, 3],by decide +kernel⟩
  · exact ofChecked _ (by decide +kernel)
  · exact Or.inl ⟨[0, 4, 5, 2, 3],by decide +kernel⟩
  · exact Or.inl ⟨[0, 4, 2, 1, 3],by decide +kernel⟩
  · exact Or.inl ⟨[0, 4, 2, 1, 3],by decide +kernel⟩
  · exact Or.inl ⟨[0, 4, 2, 1, 3],by decide +kernel⟩
  · exact Or.inl ⟨[0, 4, 2, 1, 3],by decide +kernel⟩
  · exact ofChecked _ (by decide +kernel)
  · exact ofChecked _ (by decide +kernel)
  · exact ofChecked _ (by decide +kernel)
  · exact ofChecked _ (by decide +kernel)
  · exact ofChecked _ (by decide +kernel)
  · exact ofChecked _ (by decide +kernel)
  · exact ofChecked _ (by decide +kernel)
  · exact ofChecked _ (by decide +kernel)
  · exact ofChecked _ (by decide +kernel)
  · exact ofChecked _ (by decide +kernel)
  · exact ofChecked _ (by decide +kernel)
  · exact ofChecked _ (by decide +kernel)
  · exact ofChecked _ (by decide +kernel)
  · exact ofChecked _ (by decide +kernel)
  · exact ofChecked _ (by decide +kernel)
  · exact ofChecked _ (by decide +kernel)
  · exact ofChecked _ (by decide +kernel)
  · exact Or.inl ⟨[0, 1, 4, 5, 3],by decide +kernel⟩
  · exact ofChecked _ (by decide +kernel)
  · exact Or.inl ⟨[0, 1, 4, 5, 3],by decide +kernel⟩
  · exact ofChecked _ (by decide +kernel)
  · exact Or.inl ⟨[0, 1, 4, 5, 3],by decide +kernel⟩
  · exact ofChecked _ (by decide +kernel)
  · exact Or.inl ⟨[0, 1, 4, 5, 3],by decide +kernel⟩
  · exact Or.inl ⟨[0, 2, 1, 4, 3],by decide +kernel⟩
  · exact Or.inl ⟨[0, 1, 4, 5, 3],by decide +kernel⟩
  · exact Or.inl ⟨[0, 2, 1, 4, 3],by decide +kernel⟩
  · exact Or.inl ⟨[0, 1, 4, 5, 3],by decide +kernel⟩
  · exact Or.inl ⟨[0, 2, 1, 4, 3],by decide +kernel⟩
  · exact Or.inl ⟨[0, 1, 4, 5, 3],by decide +kernel⟩
  · exact Or.inl ⟨[0, 2, 1, 4, 3],by decide +kernel⟩
  · exact Or.inl ⟨[0, 1, 4, 5, 3],by decide +kernel⟩

theorem mixed (mirror a b d : Bool) : Choice (mixedEdges mirror a b d) := by
  cases mirror <;> cases a <;> cases b <;> cases d
  · exact ofChecked _ (by decide +kernel)
  · exact Or.inl ⟨[0, 1, 2, 4, 5, 3],by decide +kernel⟩
  · exact ofChecked _ (by decide +kernel)
  · exact Or.inl ⟨[0, 1, 2, 4, 5, 3],by decide +kernel⟩
  · exact ofChecked _ (by decide +kernel)
  · exact Or.inl ⟨[0, 1, 2, 4, 5, 3],by decide +kernel⟩
  · exact ofChecked _ (by decide +kernel)
  · exact Or.inl ⟨[0, 1, 2, 4, 5, 3],by decide +kernel⟩
  · exact ofChecked _ (by decide +kernel)
  · exact Or.inl ⟨[0, 1, 4, 5, 3],by decide +kernel⟩
  · exact ofChecked _ (by decide +kernel)
  · exact Or.inl ⟨[0, 1, 4, 5, 3],by decide +kernel⟩
  · exact ofChecked _ (by decide +kernel)
  · exact Or.inl ⟨[0, 1, 4, 5, 3],by decide +kernel⟩
  · exact ofChecked _ (by decide +kernel)
  · exact Or.inl ⟨[0, 1, 4, 5, 3],by decide +kernel⟩

#print axioms choose
#print axioms mixed
end Erdos556External.C20Q3FanChoices
