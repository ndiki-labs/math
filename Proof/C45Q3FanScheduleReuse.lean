module
import all C45Q3FanSchedule

namespace Erdos556External.C45Q3FanScheduleReuse

open Odd29ContactRoutes Odd34FanData Odd31ThreeFanData C36ThreeFanData
open C32Q3Tiles C32Q3FanPayment C45Q3FanSchedule
set_option autoImplicit false
universe u

def Block := Nat×Nat

def blockCell (x : Block) : Cell := ⟨x.1,x.2,[]⟩

def ValidBlocks (S : Roads 6) (blocks : List Block) : Prop :=
  ∀ i : Fin blocks.length, S.Valid blocks[i].1 ∧ checked S (blockCell blocks[i]).tile=true

instance (S : Roads 6) (blocks : List Block) : Decidable (ValidBlocks S blocks) := by
  unfold ValidBlocks
  infer_instance

def Schedule (blocks : List Block) (paid : Nat) (normal : Fin 43→List (Fin blocks.length)) : Prop :=
  ∀ p : Fin 43,16≤p.val →
    let data := (normal p).map (fun i=>blockCell blocks[i])
    let tiles := data.map Cell.tile
    p.val+1≤(tiles.map Tile.width).sum ∧ (tiles.map Tile.quota).sum≤p.val+11-paid

instance (blocks : List Block) (paid : Nat) (normal : Fin 43→List (Fin blocks.length)) :
    Decidable (Schedule blocks paid normal) := by
  unfold Schedule
  infer_instance

set_option maxHeartbeats 0 in
theorem pay {E : Edges} {W : Cover 3} (four : W.rows.length=4)
    (S : Roads 6) (rowEq : ∀ i : Fin 4,S.rows i=W.atRow (Fin.cast four.symm i))
    (minimal : ∀ a b,adjacency S.edges a b→link E a b) (bounded : charged E W≤16)
    (blocks : List Block) (valid : ValidBlocks S blocks)
    (normal : Fin 43→List (Fin blocks.length)) (schedule : Schedule blocks (charged E W) normal) :
    PlanFor.{u} E W four := by
  intro V p m G P label once away absent physical long roof one _
  let index : Fin 43 := ⟨p,by omega⟩
  let rows := normal index
  let data := rows.map (fun i=>blockCell blocks[i])
  have sums := schedule index long
  change p+1≤_ ∧ _≤p+11-charged E W at sums
  have bill : tilesChecked E S (p+1) 0 (p+11-charged E W) true data := by
    refine ⟨sums.1,sums.2,?_⟩
    intro i
    let j : Fin rows.length := ⟨i.val,by simpa only [data,List.length_map] using i.isLt⟩
    have entry : data[i]=blockCell blocks[rows[j]] := by simp [data,j]
    rw [entry]
    exact ⟨(valid rows[j]).1,(valid rows[j]).2,fun _=>rfl,fun _ hit=>False.elim (List.not_mem_nil hit)⟩
  have rename := Equiv.sum_comp (finCongr four.symm) (fun r : Fin W.rows.length=>PathDoubleSweep.contacts P (label (W.atRow r)))
  simp only [finCongr_apply,←rowEq] at rename
  rw [←rename]
  have payment := use_table G P label once away absent E physical S minimal true data bill
    (fun impossible=>Bool.noConfusion impossible)
  omega

#print axioms pay
end Erdos556External.C45Q3FanScheduleReuse
