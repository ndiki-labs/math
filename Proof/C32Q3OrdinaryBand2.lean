module
import all C32Q3FanSeal

namespace Erdos556External.C32Q3Four0_1_0100

open Odd29ContactRoutes Odd34FanData Odd31ThreeFanData C36ThreeFanData
open C32Q3FanExecute C32Q3FanPayment C32Q3FanSchedule
open C32Q3FanSeal C32Q3Tiles
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 65536
universe u

private def E : Odd31ThreeFanData.Edges := routeEdges 1 false true false false

private def W : Cover 3 := ⟨[1, 2, 4, 5],[1, 2, 3, 4, 0, 5],[((1,2),[some 0, some 1, none, some 2, some 3]), ((1,4),[some 0, some 1, none, some 4, some 3]), ((1,5),[some 0, some 1, none, some 5, some 3]), ((2,4),[some 0, some 1, some 2, none, some 4, some 3]), ((2,5),[some 0, some 1, some 2, none, some 5, some 3]), ((4,5),[some 0, some 4, none, some 5, some 3])],[]⟩

private def S : Roads 6 where
  rows i := ([1, 2, 4, 5][i.val]?)
    |>.getD 0
  edges := E
  mask a b := (([[2, 62, 124, 124], [62, 2, 124, 124], [124, 124, 2, 124], [124, 124, 124, 2]][a.val]?).getD [])[b.val]?.getD 0
  routes a b d := match a.val,b.val,d with
    | 0,0,1 => [1]
    | 0,1,1 => [1, 2]
    | 0,1,2 => [1, 2]
    | 0,1,3 => [1, 3, 2]
    | 0,1,4 => [1, 0, 4, 3, 2]
    | 0,1,5 => [1, 0, 4, 3, 2]
    | 0,2,2 => [1, 0, 4]
    | 0,2,3 => [1, 0, 4]
    | 0,2,4 => [1, 0, 5, 3, 4]
    | 0,2,5 => [1, 0, 5, 3, 4]
    | 0,2,6 => [1, 2, 3, 5, 0, 4]
    | 0,3,2 => [1, 0, 5]
    | 0,3,3 => [1, 0, 5]
    | 0,3,4 => [1, 0, 4, 3, 5]
    | 0,3,5 => [1, 0, 4, 3, 5]
    | 0,3,6 => [1, 2, 3, 4, 0, 5]
    | 1,0,1 => [2, 1]
    | 1,0,2 => [2, 1]
    | 1,0,3 => [2, 3, 1]
    | 1,0,4 => [2, 3, 4, 0, 1]
    | 1,0,5 => [2, 3, 4, 0, 1]
    | 1,1,1 => [2]
    | 1,2,2 => [2, 3, 4]
    | 1,2,3 => [2, 1, 0, 4]
    | 1,2,4 => [2, 1, 0, 4]
    | 1,2,5 => [2, 1, 0, 5, 3, 4]
    | 1,2,6 => [2, 1, 0, 5, 3, 4]
    | 1,3,2 => [2, 3, 5]
    | 1,3,3 => [2, 1, 0, 5]
    | 1,3,4 => [2, 1, 0, 5]
    | 1,3,5 => [2, 1, 0, 4, 3, 5]
    | 1,3,6 => [2, 1, 0, 4, 3, 5]
    | 2,0,2 => [4, 0, 1]
    | 2,0,3 => [4, 0, 1]
    | 2,0,4 => [4, 0, 5, 3, 1]
    | 2,0,5 => [4, 0, 5, 3, 1]
    | 2,0,6 => [4, 0, 5, 3, 2, 1]
    | 2,1,2 => [4, 3, 2]
    | 2,1,3 => [4, 0, 1, 2]
    | 2,1,4 => [4, 0, 1, 2]
    | 2,1,5 => [4, 0, 1, 3, 2]
    | 2,1,6 => [4, 0, 5, 3, 1, 2]
    | 2,2,1 => [4]
    | 2,3,2 => [4, 0, 5]
    | 2,3,3 => [4, 0, 5]
    | 2,3,4 => [4, 0, 1, 3, 5]
    | 2,3,5 => [4, 0, 1, 2, 3, 5]
    | 2,3,6 => [4, 0, 1, 2, 3, 5]
    | 3,0,2 => [5, 0, 1]
    | 3,0,3 => [5, 0, 1]
    | 3,0,4 => [5, 0, 4, 3, 1]
    | 3,0,5 => [5, 0, 4, 3, 1]
    | 3,0,6 => [5, 0, 4, 3, 2, 1]
    | 3,1,2 => [5, 3, 2]
    | 3,1,3 => [5, 0, 1, 2]
    | 3,1,4 => [5, 0, 1, 2]
    | 3,1,5 => [5, 0, 1, 3, 2]
    | 3,1,6 => [5, 0, 4, 3, 1, 2]
    | 3,2,2 => [5, 0, 4]
    | 3,2,3 => [5, 0, 4]
    | 3,2,4 => [5, 0, 1, 3, 4]
    | 3,2,5 => [5, 0, 1, 2, 3, 4]
    | 3,2,6 => [5, 0, 1, 2, 3, 4]
    | 3,3,1 => [5]
    | _,_,_ => []

private def standard (i : Fin 14) : List Cell :=
  match i.val with
  | 0 => [⟨7,5,[]⟩, ⟨10,9,[]⟩]
  | 1 => [⟨6,5,[]⟩, ⟨6,5,[]⟩, ⟨6,5,[]⟩]
  | 2 => [⟨6,5,[]⟩, ⟨6,5,[]⟩, ⟨7,5,[]⟩]
  | 3 => [⟨6,5,[]⟩, ⟨7,5,[]⟩, ⟨7,5,[]⟩]
  | 4 => [⟨7,5,[]⟩, ⟨7,5,[]⟩, ⟨7,5,[]⟩]
  | 5 => [⟨7,5,[]⟩, ⟨7,5,[]⟩, ⟨8,8,[]⟩]
  | 6 => [⟨7,5,[]⟩, ⟨7,5,[]⟩, ⟨9,8,[]⟩]
  | 7 => [⟨7,5,[]⟩, ⟨7,5,[]⟩, ⟨10,9,[]⟩]
  | 8 => [⟨6,5,[]⟩, ⟨6,5,[]⟩, ⟨6,5,[]⟩, ⟨7,5,[]⟩]
  | 9 => [⟨6,5,[]⟩, ⟨6,5,[]⟩, ⟨7,5,[]⟩, ⟨7,5,[]⟩]
  | 10 => [⟨6,5,[]⟩, ⟨7,5,[]⟩, ⟨7,5,[]⟩, ⟨7,5,[]⟩]
  | 11 => [⟨7,5,[]⟩, ⟨7,5,[]⟩, ⟨7,5,[]⟩, ⟨7,5,[]⟩]
  | 12 => [⟨7,5,[]⟩, ⟨7,5,[]⟩, ⟨7,5,[]⟩, ⟨8,8,[]⟩]
  | 13 => [⟨7,5,[]⟩, ⟨7,5,[]⟩, ⟨7,5,[]⟩, ⟨9,8,[]⟩]
  | _ => []

private def anchored (i : Fin 14) (j : Fin 22) : List Cell :=
  match i.val,j.val with
  | _,_ => []

private def forms : List Tile := [⟨6,5,[]⟩, ⟨7,5,[]⟩, ⟨8,8,[]⟩, ⟨9,8,[]⟩, ⟨10,9,[]⟩]

private theorem forms_ok : ShapeOK S forms := by decide +kernel
private theorem regular_geometry :
    ∀ n, total (standard n)+charged E W≤n.val+25 ∧
      Basic E S (n.val+17) 0 (total (standard n)) true (standard n) ∧ HasForms (standard n) forms := by
  decide +kernel
private theorem anchored_geometry :
    ∀ (n : Fin 14) (i : Fin 22),i.val+8≤n.val+16 → n.val+23<total (standard n)+charged E W →
      Basic E S (n.val+17) i.val (n.val+23-charged E W) false (anchored n i) ∧ HasForms (anchored n i) forms := by
  decide +kernel
private theorem standard_ok : StandardOK E S (charged E W) standard := by
  intro n
  obtain ⟨budget,geometry,included⟩ := regular_geometry n
  exact ⟨budget,assemble geometry forms_ok included⟩
private theorem anchored_ok : AnchoredOK E S (charged E W) standard anchored := by
  intro n i fits cost
  obtain ⟨geometry,included⟩ := anchored_geometry n i fits cost
  exact assemble geometry forms_ok included

theorem select : Choice.{u} (routeEdges 1 false true false false) := by
  let four : W.rows.length=4 := rfl
  refine Or.inr ⟨W,by decide +kernel,Or.inr ⟨four,?_⟩⟩
  have sub : ∀ a b,adjacency S.edges a b→link E a b := fun _ _ h=>h
  exact @C32Q3FanSchedule.pay.{u} E W four S (by decide +kernel) sub
    (by decide +kernel) standard anchored standard_ok anchored_ok

#print axioms select
end Erdos556External.C32Q3Four0_1_0100

namespace Erdos556External.C32Q3Four0_1_0110

open Odd29ContactRoutes Odd34FanData Odd31ThreeFanData C36ThreeFanData
open C32Q3FanExecute C32Q3FanPayment C32Q3FanSchedule
open C32Q3FanSeal C32Q3Tiles
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 65536
universe u

private def E : Odd31ThreeFanData.Edges := routeEdges 1 false true true false

private def W : Cover 3 := ⟨[1, 2, 4, 5],[1, 2, 3, 4, 0, 5],[((1,2),[some 0, some 1, none, some 2, some 3]), ((1,4),[some 0, some 1, none, some 4, some 3]), ((1,5),[some 0, some 1, none, some 5, some 3]), ((2,4),[some 0, some 1, some 2, none, some 4, some 3]), ((2,5),[some 0, some 1, some 2, none, some 5, some 3]), ((4,5),[some 0, some 4, none, some 5, some 3])],[]⟩

private def S : Roads 6 where
  rows i := ([1, 2, 4, 5][i.val]?)
    |>.getD 0
  edges := E
  mask a b := (([[2, 62, 124, 124], [62, 2, 124, 124], [124, 124, 2, 124], [124, 124, 124, 2]][a.val]?).getD [])[b.val]?.getD 0
  routes a b d := match a.val,b.val,d with
    | 0,0,1 => [1]
    | 0,1,1 => [1, 2]
    | 0,1,2 => [1, 2]
    | 0,1,3 => [1, 0, 3, 2]
    | 0,1,4 => [1, 0, 3, 2]
    | 0,1,5 => [1, 0, 4, 3, 2]
    | 0,2,2 => [1, 0, 4]
    | 0,2,3 => [1, 0, 3, 4]
    | 0,2,4 => [1, 0, 3, 4]
    | 0,2,5 => [1, 0, 5, 3, 4]
    | 0,2,6 => [1, 2, 3, 5, 0, 4]
    | 0,3,2 => [1, 0, 5]
    | 0,3,3 => [1, 0, 3, 5]
    | 0,3,4 => [1, 0, 3, 5]
    | 0,3,5 => [1, 0, 4, 3, 5]
    | 0,3,6 => [1, 2, 3, 4, 0, 5]
    | 1,0,1 => [2, 1]
    | 1,0,2 => [2, 1]
    | 1,0,3 => [2, 3, 0, 1]
    | 1,0,4 => [2, 3, 0, 1]
    | 1,0,5 => [2, 3, 4, 0, 1]
    | 1,1,1 => [2]
    | 1,2,2 => [2, 3, 4]
    | 1,2,3 => [2, 1, 0, 4]
    | 1,2,4 => [2, 1, 0, 3, 4]
    | 1,2,5 => [2, 1, 0, 3, 4]
    | 1,2,6 => [2, 1, 0, 5, 3, 4]
    | 1,3,2 => [2, 3, 5]
    | 1,3,3 => [2, 1, 0, 5]
    | 1,3,4 => [2, 1, 0, 3, 5]
    | 1,3,5 => [2, 1, 0, 3, 5]
    | 1,3,6 => [2, 1, 0, 4, 3, 5]
    | 2,0,2 => [4, 0, 1]
    | 2,0,3 => [4, 0, 1]
    | 2,0,4 => [4, 0, 3, 1]
    | 2,0,5 => [4, 0, 3, 2, 1]
    | 2,0,6 => [4, 0, 5, 3, 2, 1]
    | 2,1,2 => [4, 3, 2]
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
    | 3,0,4 => [5, 0, 3, 1]
    | 3,0,5 => [5, 0, 3, 2, 1]
    | 3,0,6 => [5, 0, 4, 3, 2, 1]
    | 3,1,2 => [5, 3, 2]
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

private def standard (i : Fin 14) : List Cell :=
  match i.val with
  | 0 => [⟨7,5,[]⟩, ⟨10,9,[]⟩]
  | 1 => [⟨6,5,[]⟩, ⟨6,5,[]⟩, ⟨6,5,[]⟩]
  | 2 => [⟨6,5,[]⟩, ⟨6,5,[]⟩, ⟨7,5,[]⟩]
  | 3 => [⟨6,5,[]⟩, ⟨7,5,[]⟩, ⟨7,5,[]⟩]
  | 4 => [⟨7,5,[]⟩, ⟨7,5,[]⟩, ⟨7,5,[]⟩]
  | 5 => [⟨7,5,[]⟩, ⟨7,5,[]⟩, ⟨8,8,[]⟩]
  | 6 => [⟨7,5,[]⟩, ⟨7,5,[]⟩, ⟨9,8,[]⟩]
  | 7 => [⟨7,5,[]⟩, ⟨7,5,[]⟩, ⟨10,9,[]⟩]
  | 8 => [⟨6,5,[]⟩, ⟨6,5,[]⟩, ⟨6,5,[]⟩, ⟨7,5,[]⟩]
  | 9 => [⟨6,5,[]⟩, ⟨6,5,[]⟩, ⟨7,5,[]⟩, ⟨7,5,[]⟩]
  | 10 => [⟨6,5,[]⟩, ⟨7,5,[]⟩, ⟨7,5,[]⟩, ⟨7,5,[]⟩]
  | 11 => [⟨7,5,[]⟩, ⟨7,5,[]⟩, ⟨7,5,[]⟩, ⟨7,5,[]⟩]
  | 12 => [⟨7,5,[]⟩, ⟨7,5,[]⟩, ⟨7,5,[]⟩, ⟨8,8,[]⟩]
  | 13 => [⟨7,5,[]⟩, ⟨7,5,[]⟩, ⟨7,5,[]⟩, ⟨9,8,[]⟩]
  | _ => []

private def anchored (i : Fin 14) (j : Fin 22) : List Cell :=
  match i.val,j.val with
  | _,_ => []

private def forms : List Tile := [⟨6,5,[]⟩, ⟨7,5,[]⟩, ⟨8,8,[]⟩, ⟨9,8,[]⟩, ⟨10,9,[]⟩]

private theorem forms_ok : ShapeOK S forms := by decide +kernel
private theorem regular_geometry :
    ∀ n, total (standard n)+charged E W≤n.val+25 ∧
      Basic E S (n.val+17) 0 (total (standard n)) true (standard n) ∧ HasForms (standard n) forms := by
  decide +kernel
private theorem anchored_geometry :
    ∀ (n : Fin 14) (i : Fin 22),i.val+8≤n.val+16 → n.val+23<total (standard n)+charged E W →
      Basic E S (n.val+17) i.val (n.val+23-charged E W) false (anchored n i) ∧ HasForms (anchored n i) forms := by
  decide +kernel
private theorem standard_ok : StandardOK E S (charged E W) standard := by
  intro n
  obtain ⟨budget,geometry,included⟩ := regular_geometry n
  exact ⟨budget,assemble geometry forms_ok included⟩
private theorem anchored_ok : AnchoredOK E S (charged E W) standard anchored := by
  intro n i fits cost
  obtain ⟨geometry,included⟩ := anchored_geometry n i fits cost
  exact assemble geometry forms_ok included

theorem select : Choice.{u} (routeEdges 1 false true true false) := by
  let four : W.rows.length=4 := rfl
  refine Or.inr ⟨W,by decide +kernel,Or.inr ⟨four,?_⟩⟩
  have sub : ∀ a b,adjacency S.edges a b→link E a b := fun _ _ h=>h
  exact @C32Q3FanSchedule.pay.{u} E W four S (by decide +kernel) sub
    (by decide +kernel) standard anchored standard_ok anchored_ok

#print axioms select
end Erdos556External.C32Q3Four0_1_0110

namespace Erdos556External.C32Q3Four0_1_1000

open Odd29ContactRoutes Odd34FanData Odd31ThreeFanData C36ThreeFanData
open C32Q3FanExecute C32Q3FanPayment C32Q3FanSchedule
open C32Q3FanSeal C32Q3Tiles
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 65536
universe u

private def E : Odd31ThreeFanData.Edges := routeEdges 1 true false false false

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
    | 0,1,4 => [1, 0, 4, 3, 2]
    | 0,1,5 => [1, 0, 4, 3, 2]
    | 0,2,2 => [1, 0, 4]
    | 0,2,3 => [1, 0, 4]
    | 0,2,4 => [1, 0, 2, 3, 4]
    | 0,2,5 => [1, 0, 2, 3, 4]
    | 0,2,6 => [1, 2, 0, 5, 3, 4]
    | 0,3,2 => [1, 0, 5]
    | 0,3,3 => [1, 0, 5]
    | 0,3,4 => [1, 0, 2, 3, 5]
    | 0,3,5 => [1, 0, 2, 3, 5]
    | 0,3,6 => [1, 2, 0, 4, 3, 5]
    | 1,0,1 => [2, 1]
    | 1,0,2 => [2, 0, 1]
    | 1,0,3 => [2, 0, 1]
    | 1,0,4 => [2, 3, 4, 0, 1]
    | 1,0,5 => [2, 3, 4, 0, 1]
    | 1,1,1 => [2]
    | 1,2,2 => [2, 0, 4]
    | 1,2,3 => [2, 0, 4]
    | 1,2,4 => [2, 0, 5, 3, 4]
    | 1,2,5 => [2, 0, 5, 3, 4]
    | 1,2,6 => [2, 1, 0, 5, 3, 4]
    | 1,3,2 => [2, 0, 5]
    | 1,3,3 => [2, 0, 5]
    | 1,3,4 => [2, 0, 4, 3, 5]
    | 1,3,5 => [2, 0, 4, 3, 5]
    | 1,3,6 => [2, 1, 0, 4, 3, 5]
    | 2,0,2 => [4, 0, 1]
    | 2,0,3 => [4, 0, 1]
    | 2,0,4 => [4, 0, 2, 1]
    | 2,0,5 => [4, 0, 5, 3, 2, 1]
    | 2,0,6 => [4, 0, 5, 3, 2, 1]
    | 2,1,2 => [4, 0, 2]
    | 2,1,3 => [4, 0, 1, 2]
    | 2,1,4 => [4, 0, 1, 2]
    | 2,1,5 => [4, 0, 5, 3, 2]
    | 2,1,6 => [4, 3, 5, 0, 1, 2]
    | 2,2,1 => [4]
    | 2,3,2 => [4, 0, 5]
    | 2,3,3 => [4, 0, 5]
    | 2,3,4 => [4, 0, 2, 3, 5]
    | 2,3,5 => [4, 0, 1, 2, 3, 5]
    | 2,3,6 => [4, 0, 1, 2, 3, 5]
    | 3,0,2 => [5, 0, 1]
    | 3,0,3 => [5, 0, 1]
    | 3,0,4 => [5, 0, 2, 1]
    | 3,0,5 => [5, 0, 4, 3, 2, 1]
    | 3,0,6 => [5, 0, 4, 3, 2, 1]
    | 3,1,2 => [5, 0, 2]
    | 3,1,3 => [5, 0, 1, 2]
    | 3,1,4 => [5, 0, 1, 2]
    | 3,1,5 => [5, 0, 4, 3, 2]
    | 3,1,6 => [5, 3, 4, 0, 1, 2]
    | 3,2,2 => [5, 0, 4]
    | 3,2,3 => [5, 0, 4]
    | 3,2,4 => [5, 0, 2, 3, 4]
    | 3,2,5 => [5, 0, 1, 2, 3, 4]
    | 3,2,6 => [5, 0, 1, 2, 3, 4]
    | 3,3,1 => [5]
    | _,_,_ => []

private def standard (i : Fin 14) : List Cell :=
  match i.val with
  | 0 => [⟨7,5,[]⟩, ⟨10,9,[]⟩]
  | 1 => [⟨6,5,[]⟩, ⟨6,5,[]⟩, ⟨6,5,[]⟩]
  | 2 => [⟨6,5,[]⟩, ⟨6,5,[]⟩, ⟨7,5,[]⟩]
  | 3 => [⟨6,5,[]⟩, ⟨7,5,[]⟩, ⟨7,5,[]⟩]
  | 4 => [⟨7,5,[]⟩, ⟨7,5,[]⟩, ⟨7,5,[]⟩]
  | 5 => [⟨7,5,[]⟩, ⟨7,5,[]⟩, ⟨8,8,[]⟩]
  | 6 => [⟨7,5,[]⟩, ⟨7,5,[]⟩, ⟨9,8,[]⟩]
  | 7 => [⟨7,5,[]⟩, ⟨7,5,[]⟩, ⟨10,9,[]⟩]
  | 8 => [⟨6,5,[]⟩, ⟨6,5,[]⟩, ⟨6,5,[]⟩, ⟨7,5,[]⟩]
  | 9 => [⟨6,5,[]⟩, ⟨6,5,[]⟩, ⟨7,5,[]⟩, ⟨7,5,[]⟩]
  | 10 => [⟨6,5,[]⟩, ⟨7,5,[]⟩, ⟨7,5,[]⟩, ⟨7,5,[]⟩]
  | 11 => [⟨7,5,[]⟩, ⟨7,5,[]⟩, ⟨7,5,[]⟩, ⟨7,5,[]⟩]
  | 12 => [⟨7,5,[]⟩, ⟨7,5,[]⟩, ⟨7,5,[]⟩, ⟨8,8,[]⟩]
  | 13 => [⟨7,5,[]⟩, ⟨7,5,[]⟩, ⟨7,5,[]⟩, ⟨9,8,[]⟩]
  | _ => []

private def anchored (i : Fin 14) (j : Fin 22) : List Cell :=
  match i.val,j.val with
  | _,_ => []

private def forms : List Tile := [⟨6,5,[]⟩, ⟨7,5,[]⟩, ⟨8,8,[]⟩, ⟨9,8,[]⟩, ⟨10,9,[]⟩]

private theorem forms_ok : ShapeOK S forms := by decide +kernel
private theorem regular_geometry :
    ∀ n, total (standard n)+charged E W≤n.val+25 ∧
      Basic E S (n.val+17) 0 (total (standard n)) true (standard n) ∧ HasForms (standard n) forms := by
  decide +kernel
private theorem anchored_geometry :
    ∀ (n : Fin 14) (i : Fin 22),i.val+8≤n.val+16 → n.val+23<total (standard n)+charged E W →
      Basic E S (n.val+17) i.val (n.val+23-charged E W) false (anchored n i) ∧ HasForms (anchored n i) forms := by
  decide +kernel
private theorem standard_ok : StandardOK E S (charged E W) standard := by
  intro n
  obtain ⟨budget,geometry,included⟩ := regular_geometry n
  exact ⟨budget,assemble geometry forms_ok included⟩
private theorem anchored_ok : AnchoredOK E S (charged E W) standard anchored := by
  intro n i fits cost
  obtain ⟨geometry,included⟩ := anchored_geometry n i fits cost
  exact assemble geometry forms_ok included

theorem select : Choice.{u} (routeEdges 1 true false false false) := by
  let four : W.rows.length=4 := rfl
  refine Or.inr ⟨W,by decide +kernel,Or.inr ⟨four,?_⟩⟩
  have sub : ∀ a b,adjacency S.edges a b→link E a b := fun _ _ h=>h
  exact @C32Q3FanSchedule.pay.{u} E W four S (by decide +kernel) sub
    (by decide +kernel) standard anchored standard_ok anchored_ok

#print axioms select
end Erdos556External.C32Q3Four0_1_1000

namespace Erdos556External.C32Q3Four0_1_1010

open Odd29ContactRoutes Odd34FanData Odd31ThreeFanData C36ThreeFanData
open C32Q3FanExecute C32Q3FanPayment C32Q3FanSchedule
open C32Q3FanSeal C32Q3Tiles
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 65536
universe u

private def E : Odd31ThreeFanData.Edges := routeEdges 1 true false true false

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
    | 1,0,4 => [2, 3, 0, 1]
    | 1,0,5 => [2, 3, 4, 0, 1]
    | 1,1,1 => [2]
    | 1,2,2 => [2, 0, 4]
    | 1,2,3 => [2, 0, 3, 4]
    | 1,2,4 => [2, 0, 3, 4]
    | 1,2,5 => [2, 0, 5, 3, 4]
    | 1,2,6 => [2, 1, 0, 5, 3, 4]
    | 1,3,2 => [2, 0, 5]
    | 1,3,3 => [2, 0, 3, 5]
    | 1,3,4 => [2, 0, 3, 5]
    | 1,3,5 => [2, 0, 4, 3, 5]
    | 1,3,6 => [2, 1, 0, 4, 3, 5]
    | 2,0,2 => [4, 0, 1]
    | 2,0,3 => [4, 0, 1]
    | 2,0,4 => [4, 0, 2, 1]
    | 2,0,5 => [4, 0, 3, 2, 1]
    | 2,0,6 => [4, 0, 5, 3, 2, 1]
    | 2,1,2 => [4, 0, 2]
    | 2,1,3 => [4, 0, 1, 2]
    | 2,1,4 => [4, 0, 1, 2]
    | 2,1,5 => [4, 0, 5, 3, 2]
    | 2,1,6 => [4, 3, 5, 0, 1, 2]
    | 2,2,1 => [4]
    | 2,3,2 => [4, 0, 5]
    | 2,3,3 => [4, 0, 3, 5]
    | 2,3,4 => [4, 0, 2, 3, 5]
    | 2,3,5 => [4, 0, 1, 2, 3, 5]
    | 2,3,6 => [4, 0, 1, 2, 3, 5]
    | 3,0,2 => [5, 0, 1]
    | 3,0,3 => [5, 0, 1]
    | 3,0,4 => [5, 0, 2, 1]
    | 3,0,5 => [5, 0, 3, 2, 1]
    | 3,0,6 => [5, 0, 4, 3, 2, 1]
    | 3,1,2 => [5, 0, 2]
    | 3,1,3 => [5, 0, 1, 2]
    | 3,1,4 => [5, 0, 1, 2]
    | 3,1,5 => [5, 0, 4, 3, 2]
    | 3,1,6 => [5, 3, 4, 0, 1, 2]
    | 3,2,2 => [5, 0, 4]
    | 3,2,3 => [5, 0, 3, 4]
    | 3,2,4 => [5, 0, 2, 3, 4]
    | 3,2,5 => [5, 0, 1, 2, 3, 4]
    | 3,2,6 => [5, 0, 1, 2, 3, 4]
    | 3,3,1 => [5]
    | _,_,_ => []

private def standard (i : Fin 14) : List Cell :=
  match i.val with
  | 0 => [⟨7,5,[]⟩, ⟨10,9,[]⟩]
  | 1 => [⟨6,5,[]⟩, ⟨6,5,[]⟩, ⟨6,5,[]⟩]
  | 2 => [⟨6,5,[]⟩, ⟨6,5,[]⟩, ⟨7,5,[]⟩]
  | 3 => [⟨6,5,[]⟩, ⟨7,5,[]⟩, ⟨7,5,[]⟩]
  | 4 => [⟨7,5,[]⟩, ⟨7,5,[]⟩, ⟨7,5,[]⟩]
  | 5 => [⟨7,5,[]⟩, ⟨7,5,[]⟩, ⟨8,8,[]⟩]
  | 6 => [⟨7,5,[]⟩, ⟨7,5,[]⟩, ⟨9,8,[]⟩]
  | 7 => [⟨7,5,[]⟩, ⟨7,5,[]⟩, ⟨10,9,[]⟩]
  | 8 => [⟨6,5,[]⟩, ⟨6,5,[]⟩, ⟨6,5,[]⟩, ⟨7,5,[]⟩]
  | 9 => [⟨6,5,[]⟩, ⟨6,5,[]⟩, ⟨7,5,[]⟩, ⟨7,5,[]⟩]
  | 10 => [⟨6,5,[]⟩, ⟨7,5,[]⟩, ⟨7,5,[]⟩, ⟨7,5,[]⟩]
  | 11 => [⟨7,5,[]⟩, ⟨7,5,[]⟩, ⟨7,5,[]⟩, ⟨7,5,[]⟩]
  | 12 => [⟨7,5,[]⟩, ⟨7,5,[]⟩, ⟨7,5,[]⟩, ⟨8,8,[]⟩]
  | 13 => [⟨7,5,[]⟩, ⟨7,5,[]⟩, ⟨7,5,[]⟩, ⟨9,8,[]⟩]
  | _ => []

private def anchored (i : Fin 14) (j : Fin 22) : List Cell :=
  match i.val,j.val with
  | _,_ => []

private def forms : List Tile := [⟨6,5,[]⟩, ⟨7,5,[]⟩, ⟨8,8,[]⟩, ⟨9,8,[]⟩, ⟨10,9,[]⟩]

private theorem forms_ok : ShapeOK S forms := by decide +kernel
private theorem regular_geometry :
    ∀ n, total (standard n)+charged E W≤n.val+25 ∧
      Basic E S (n.val+17) 0 (total (standard n)) true (standard n) ∧ HasForms (standard n) forms := by
  decide +kernel
private theorem anchored_geometry :
    ∀ (n : Fin 14) (i : Fin 22),i.val+8≤n.val+16 → n.val+23<total (standard n)+charged E W →
      Basic E S (n.val+17) i.val (n.val+23-charged E W) false (anchored n i) ∧ HasForms (anchored n i) forms := by
  decide +kernel
private theorem standard_ok : StandardOK E S (charged E W) standard := by
  intro n
  obtain ⟨budget,geometry,included⟩ := regular_geometry n
  exact ⟨budget,assemble geometry forms_ok included⟩
private theorem anchored_ok : AnchoredOK E S (charged E W) standard anchored := by
  intro n i fits cost
  obtain ⟨geometry,included⟩ := anchored_geometry n i fits cost
  exact assemble geometry forms_ok included

theorem select : Choice.{u} (routeEdges 1 true false true false) := by
  let four : W.rows.length=4 := rfl
  refine Or.inr ⟨W,by decide +kernel,Or.inr ⟨four,?_⟩⟩
  have sub : ∀ a b,adjacency S.edges a b→link E a b := fun _ _ h=>h
  exact @C32Q3FanSchedule.pay.{u} E W four S (by decide +kernel) sub
    (by decide +kernel) standard anchored standard_ok anchored_ok

#print axioms select
end Erdos556External.C32Q3Four0_1_1010
