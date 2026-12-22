module
import all C13NineteenBlockBudget
import all Erdos556.DistinctRepresentatives

/-! Christian Hissibini, private. The true block attachment condition
constructs the complementary 14-cycle for block orders 9 through 12. -/
namespace Erdos556External.C13NineteenSmallBlock

open Erdos556 (next MonochromaticCycle)
open Erdos556.DistinctRepresentatives
open RamseyC9
open C13LongChordHole (isEdge)
set_option autoImplicit false

private def half (i : Fin 14) : Fin 7 := ⟨i.val/2,by omega⟩

private theorem alternating (colour : Erdos556.EdgeColouring 19)
    (symm : ∀ x y,colour x y=colour y x) (c : Fin 3)
    (out inside : Fin 7→Fin 19) (outInj : Function.Injective out)
    (insideInj : Function.Injective inside) (apart : ∀ i j,out i≠inside j)
    (left : ∀ i,colour (out i) (inside i)=c)
    (right : ∀ i,colour (out (next i)) (inside i)=c) :
    MonochromaticCycle 14 colour := by
  let f (i : Fin 14) := if i.val%2=0 then out (half i) else inside (half i)
  have stride : ∀ i : Fin 14,
      (i.val%2=0 → (next i).val%2≠0 ∧ half (next i)=half i) ∧
      (i.val%2≠0 → (next i).val%2=0 ∧ half (next i)=next (half i)) := by
    decide +kernel
  refine ⟨f,?_,c,?_⟩
  · intro i j eq
    by_cases ei : i.val%2=0 <;> by_cases ej : j.val%2=0 <;> simp only [f,ei,ej,ite_true,ite_false] at eq
    · have h := congrArg Fin.val (outInj eq)
      change i.val/2=j.val/2 at h
      exact Fin.ext (by omega)
    · exact (apart _ _ eq).elim
    · exact (apart _ _ eq.symm).elim
    · have h := congrArg Fin.val (insideInj eq)
      change i.val/2=j.val/2 at h
      exact Fin.ext (by omega)
  intro i
  by_cases even : i.val%2=0
  · obtain ⟨odd,same⟩ := (stride i).1 even
    simpa only [f,even,odd,ite_true,ite_false,same] using left (half i)
  obtain ⟨evenNext,move⟩ := (stride i).2 even
  simpa only [f,even,evenNext,ite_true,ite_false,move,symm (inside (half i)) (out (next (half i)))] using right (half i)

theorem cycle (colour : Erdos556.EdgeColouring 19) (symm : ∀ u v,colour u v=colour v u)
    (red green : Fin 3) (a b : Fin 19)
    (palette : ∀ u v,u≠v → ¬isEdge a b u v → colour u v=red ∨ colour u v=green)
    (D : (colourGraph colour symm red).BlockDecomposition)
    (B : VertexSubset 19) (member : B∈D.blocks) (lower : 9≤B.order) (upper : B.order≤12) :
    MonochromaticCycle 14 colour := by
  classical
  let rows := List.finRange B.order
  let vertices := rows.map B.vertex
  let omitted := if (∃ i : Fin B.order,B.vertex i=a) then b else a
  let exclude := if B.order≤11 then [omitted] else []
  let outer := available (List.finRange 19) (vertices++exclude)
  have excludeSize : exclude.length≤1 := by by_cases h : B.order≤11 <;> simp [exclude,h]
  have count : 19≤outer.length+B.order+exclude.length := by
    simpa [outer,vertices,rows,List.length_append,Nat.add_assoc] using
      available_budget (List.finRange 19) (vertices++exclude) (List.nodup_finRange 19)
  have plenty : 7≤outer.length := by
    by_cases h : B.order≤11
    · omega
    · have eq : exclude.length=0 := by simp [exclude,h]
      omega
  obtain ⟨out,once,selected⟩ := select 7 (fun _=>outer)
    (fun _=>(List.nodup_finRange 19).filter _) (fun _=>plenty)
  have fresh (i : Fin 7) : ∀ j : Fin B.order,B.vertex j≠out i := by
    intro j eq
    have h := (mem_available (out i) (List.finRange 19) (vertices++exclude)).mp (selected i)
    apply h.2
    exact List.mem_append_left _ (List.mem_map.mpr ⟨j,List.mem_finRange _,eq⟩)
  have omittedFresh (i : Fin 7) (small : B.order≤11) : out i≠omitted := by
    intro eq
    have h := (mem_available (out i) (List.finRange 19) (vertices++exclude)).mp (selected i)
    exact h.2 (List.mem_append_right _ (by simp [exclude,small,eq]))
  have redUnique (i : Fin 7) (j k : Fin B.order)
      (h : colour (out i) (B.vertex j)=red) (g : colour (out i) (B.vertex k)=red) :
      j=k :=
    D.outside_attachment B member (out i) (fresh i) j k
      ⟨(fresh i j).symm,h⟩ ⟨(fresh i k).symm,g⟩
  let redHit (i : Fin 7) : List (Fin B.order) :=
    if h : ∃ j,colour (out i) (B.vertex j)=red then [Classical.choose h] else []
  have hitSize (i : Fin 7) : (redHit i).length≤1 := by unfold redHit;split <;> simp
  have noRed (i : Fin 7) (j : Fin B.order) (ok : j∉redHit i) :
      colour (out i) (B.vertex j)≠red := by
    intro link
    let h : ∃ x,colour (out i) (B.vertex x)=red := ⟨j,link⟩
    have eq := redUnique i j (Classical.choose h) link (Classical.choose_spec h)
    exact ok (by simp [redHit,h,eq])
  let defect (x : Fin 19) : List (Fin B.order) :=
    if h : ∃ j,B.vertex j=x then [Classical.choose h] else []
  have defectSize (x : Fin 19) : (defect x).length≤1 := by unfold defect;split <;> simp
  have clearDefect (j : Fin B.order) (x : Fin 19) (ok : j∉defect x) : B.vertex j≠x := by
    intro equal
    let h : ∃ k,B.vertex k=x := ⟨j,equal⟩
    have eq := B.injective (equal.trans (Classical.choose_spec h).symm)
    exact ok (by simp [defect,h,eq])
  let holes := if B.order≤11 then [] else defect a++defect b
  have holesSize : holes.length≤2 := by
    by_cases h : B.order≤11
    · simp [holes,h]
    · simp only [holes,h,ite_false,List.length_append]
      have aSize := defectSize a
      have bSize := defectSize b
      omega
  have allowed (i : Fin 7) (j : Fin B.order) (ok : j∉holes) : ¬isEdge a b (out i) (B.vertex j) := by
    by_cases small : B.order≤11
    · by_cases inside : ∃ k : Fin B.order,B.vertex k=a
      · obtain ⟨k,h⟩ := (show ∃ k : Fin B.order,B.vertex k=a from inside)
        have q : out i≠a := fun eq=>fresh i k (h.trans eq.symm)
        have w : out i≠b := by simpa [omitted,inside] using omittedFresh i small
        exact fun z=>z.elim (fun e=>q e.1.symm) (fun e=>w e.2.symm)
      have q : out i≠a := by simpa [omitted,inside] using omittedFresh i small
      exact fun z=>z.elim (fun e=>q e.1.symm) (fun e=>inside ⟨j,e.1.symm⟩)
    have ja : B.vertex j≠a := clearDefect j a
      (fun h=>ok (by simp [holes,small,h]))
    have jb : B.vertex j≠b := clearDefect j b
      (fun h=>ok (by simp [holes,small,h]))
    exact fun z=>z.elim (fun e=>jb e.2.symm) (fun e=>ja e.1.symm)
  let bans (i : Fin 7) := redHit i++redHit (next i)++holes
  let choices (i : Fin 7) := available rows (bans i)
  have enough (i : Fin 7) : 7≤(choices i).length := by
    have total := available_budget rows (bans i) (List.nodup_finRange B.order)
    change rows.length≤(choices i).length+(bans i).length at total
    have r := hitSize i
    have s := hitSize (next i)
    simp only [rows,List.length_finRange,bans,List.length_append] at total
    by_cases small : B.order≤11
    · simp [holes,small] at total
      omega
    · omega
  obtain ⟨indices,distinct,mem⟩ := select 7 choices
    (fun i=>(List.nodup_finRange B.order).filter _) enough
  have good (i : Fin 7) : colour (out i) (B.vertex (indices i))=green ∧
      colour (out (next i)) (B.vertex (indices i))=green := by
    have ok := (mem_available (indices i) rows (bans i)).mp (mem i)
    have noHole : indices i∉holes := fun h=>ok.2 (List.mem_append_right _ h)
    refine ⟨?_,?_⟩
    · apply (palette _ _ (fresh i _).symm (allowed i _ noHole)).resolve_left
      exact noRed i _ (fun h=>ok.2 (List.mem_append_left _ (List.mem_append_left _ h)))
    · apply (palette _ _ (fresh (next i) _).symm (allowed (next i) _ noHole)).resolve_left
      exact noRed (next i) _ (fun h=>ok.2 (List.mem_append_left _ (List.mem_append_right _ h)))
  exact alternating colour symm green out (B.vertex∘indices) once
    (B.injective.comp distinct) (fun i j=>(fresh i (indices j)).symm)
    (fun i=>(good i).1) (fun i=>(good i).2)

#print axioms cycle
end Erdos556External.C13NineteenSmallBlock
