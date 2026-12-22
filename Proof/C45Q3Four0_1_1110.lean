module
import all C45Q3FanExecute
import all C45Q3FanScheduleReuse
import all C32Q3FanSeal
namespace Erdos556External.C45Q3Four0_1_1110

open Odd29ContactRoutes Odd34FanData Odd31ThreeFanData C36ThreeFanData
open C45Q3FanExecute C32Q3FanPayment C45Q3FanSchedule
open C32Q3FanSeal C32Q3Tiles C45Q3FanScheduleReuse
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 65536
universe u

private def E : Odd31ThreeFanData.Edges := routeEdges 1 true true true false

private def W : Cover 3 := ⟨[1, 2, 4, 5],[1, 2, 0, 4, 3, 5],[((1,2),[some 0, some 1, none, some 2, some 3]), ((1,4),[some 0, some 1, none, some 4, some 3]), ((1,5),[some 0, some 1, none, some 5, some 3]), ((2,4),[some 0, some 1, some 2, none, some 4, some 3]), ((2,5),[some 0, some 1, some 2, none, some 5, some 3]), ((4,5),[some 0, some 4, none, some 5, some 3])],[]⟩

private def S : Roads 6 where
  rows i := ([1, 2, 4, 5][i.val]?)
    |>.getD 0
  edges := E
  mask a b := (([[2, 62, 124, 124], [62, 2, 124, 124], [124, 124, 2, 124], [124, 124, 124, 2]][a.val]?).getD [])[b.val]?.getD 0
  routes a b d := match a.val,b.val,d with
    | 0,0,1 => [1]
    | 0,1,1 => [1, 2]
    | 0,1,2 => [1, 0, 2]
    | 0,1,3 => [1, 0, 2]
    | 0,1,4 => [1, 0, 3, 2]
    | 0,1,5 => [1, 0, 4, 3, 2]
    | 0,2,2 => [1, 0, 4]
    | 0,2,3 => [1, 0, 3, 4]
    | 0,2,4 => [1, 0, 2, 3, 4]
    | 0,2,5 => [1, 0, 2, 3, 4]
    | 0,2,6 => [1, 2, 0, 5, 3, 4]
    | 0,3,2 => [1, 0, 5]
    | 0,3,3 => [1, 0, 3, 5]
    | 0,3,4 => [1, 0, 2, 3, 5]
    | 0,3,5 => [1, 0, 2, 3, 5]
    | 0,3,6 => [1, 2, 0, 4, 3, 5]
    | 1,0,1 => [2, 1]
    | 1,0,2 => [2, 0, 1]
    | 1,0,3 => [2, 0, 1]
    | 1,0,4 => [2, 0, 3, 1]
    | 1,0,5 => [2, 0, 4, 3, 1]
    | 1,1,1 => [2]
    | 1,2,2 => [2, 0, 4]
    | 1,2,3 => [2, 0, 3, 4]
    | 1,2,4 => [2, 0, 1, 3, 4]
    | 1,2,5 => [2, 0, 1, 3, 4]
    | 1,2,6 => [2, 1, 0, 5, 3, 4]
    | 1,3,2 => [2, 0, 5]
    | 1,3,3 => [2, 0, 3, 5]
    | 1,3,4 => [2, 0, 1, 3, 5]
    | 1,3,5 => [2, 0, 1, 3, 5]
    | 1,3,6 => [2, 1, 0, 4, 3, 5]
    | 2,0,2 => [4, 0, 1]
    | 2,0,3 => [4, 0, 1]
    | 2,0,4 => [4, 0, 2, 1]
    | 2,0,5 => [4, 0, 2, 3, 1]
    | 2,0,6 => [4, 0, 5, 3, 2, 1]
    | 2,1,2 => [4, 0, 2]
    | 2,1,3 => [4, 0, 1, 2]
    | 2,1,4 => [4, 0, 1, 2]
    | 2,1,5 => [4, 0, 1, 3, 2]
    | 2,1,6 => [4, 0, 5, 3, 1, 2]
    | 2,2,1 => [4]
    | 2,3,2 => [4, 0, 5]
    | 2,3,3 => [4, 0, 3, 5]
    | 2,3,4 => [4, 0, 1, 3, 5]
    | 2,3,5 => [4, 0, 1, 2, 3, 5]
    | 2,3,6 => [4, 0, 1, 2, 3, 5]
    | 3,0,2 => [5, 0, 1]
    | 3,0,3 => [5, 0, 1]
    | 3,0,4 => [5, 0, 2, 1]
    | 3,0,5 => [5, 0, 2, 3, 1]
    | 3,0,6 => [5, 0, 4, 3, 2, 1]
    | 3,1,2 => [5, 0, 2]
    | 3,1,3 => [5, 0, 1, 2]
    | 3,1,4 => [5, 0, 1, 2]
    | 3,1,5 => [5, 0, 1, 3, 2]
    | 3,1,6 => [5, 0, 4, 3, 1, 2]
    | 3,2,2 => [5, 0, 4]
    | 3,2,3 => [5, 0, 3, 4]
    | 3,2,4 => [5, 0, 1, 3, 4]
    | 3,2,5 => [5, 0, 1, 2, 3, 4]
    | 3,2,6 => [5, 0, 1, 2, 3, 4]
    | 3,3,1 => [5]
    | _,_,_ => []

private abbrev blocks : List Block := [(6, 5), (7, 5), (8, 8), (9, 8), (10, 9)]

private def standard (p : Fin 43) : List (Fin 5) :=
  match p.val with
  | 16 => [1, 4]
  | 17 => [0, 0, 0]
  | 18 => [0, 0, 1]
  | 19 => [0, 1, 1]
  | 20 => [1, 1, 1]
  | 21 => [0, 1, 3]
  | 22 => [1, 1, 3]
  | 23 => [1, 1, 4]
  | 24 => [0, 0, 0, 1]
  | 25 => [0, 0, 1, 1]
  | 26 => [0, 1, 1, 1]
  | 27 => [1, 1, 1, 1]
  | 28 => [0, 1, 1, 3]
  | 29 => [1, 1, 1, 3]
  | 30 => [1, 1, 1, 4]
  | 31 => [0, 0, 0, 1, 1]
  | 32 => [0, 0, 1, 1, 1]
  | 33 => [0, 1, 1, 1, 1]
  | 34 => [1, 1, 1, 1, 1]
  | 35 => [0, 1, 1, 1, 3]
  | 36 => [1, 1, 1, 1, 3]
  | 37 => [1, 1, 1, 1, 4]
  | 38 => [0, 0, 0, 1, 1, 1]
  | 39 => [0, 0, 1, 1, 1, 1]
  | 40 => [0, 1, 1, 1, 1, 1]
  | 41 => [1, 1, 1, 1, 1, 1]
  | 42 => [0, 1, 1, 1, 1, 3]
  | _ => []

theorem select : Choice.{u} (routeEdges 1 true true true false) := by
  let four : W.rows.length=4 := rfl
  refine Or.inr ⟨W,by decide +kernel,Or.inr ⟨four,?_⟩⟩
  have sub : ∀ a b,adjacency S.edges a b→link E a b := fun _ _ h=>h
  exact @C45Q3FanScheduleReuse.pay.{u} E W four S (by decide +kernel) sub
    (by decide +kernel) blocks (by decide +kernel) standard (by decide +kernel)

end Erdos556External.C45Q3Four0_1_1110
