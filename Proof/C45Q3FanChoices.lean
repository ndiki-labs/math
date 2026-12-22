module
import all C45Q3Four0_0_0000
import all C45Q3Four0_0_0010
import all C45Q3Four0_0_1000
import all C45Q3Four0_0_1010
import all C45Q3Four0_1_0000
import all C45Q3Four0_1_0001
import all C45Q3Four0_1_0010
import all C45Q3Four0_1_0011
import all C45Q3Four0_1_0100
import all C45Q3Four0_1_0110
import all C45Q3Four0_1_1000
import all C45Q3Four0_1_1010
import all C45Q3Four0_1_1100
import all C45Q3Four0_1_1110
import all C45Q3Four0_2_0000
import all C45Q3Four0_2_0010
import all C45Q3Four0_2_0100
import all C45Q3Four0_2_0110
import all C45Q3Four1_0_0000
import all C45Q3Four1_0_0100
import all C45Q3Four1_0_1000
import all C45Q3Four1_0_1100
import all C45Q3Four1_1_0000
import all C45Q3Four1_1_0100
import all C45Q3Four1_1_1000
import all C45Q3Four1_1_1100

namespace Erdos556External.C45Q3FanChoices

open Odd29ContactRoutes Odd34FanData Odd31ThreeFanData C36ThreeFanData
open C45Q3FanExecute C32Q3FanPayment C45Q3FanSchedule
open C32Q3FanSeal C32Q3Tiles
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 65536
universe u

theorem choose (mode : Fin 3) (a b c d : Bool) : Choice.{u} (routeEdges mode a b c d) := by
  fin_cases mode <;> cases a <;> cases b <;> cases c <;> cases d
  · exact C45Q3Four0_0_0000.select
  · exact Or.inl ⟨[0, 4, 5, 2, 3],by decide +kernel⟩
  · exact C45Q3Four0_0_0010.select
  · exact Or.inl ⟨[0, 4, 5, 2, 3],by decide +kernel⟩
  · exact Or.inl ⟨[0, 4, 2, 1, 3],by decide +kernel⟩
  · exact Or.inl ⟨[0, 4, 2, 1, 3],by decide +kernel⟩
  · exact Or.inl ⟨[0, 4, 2, 1, 3],by decide +kernel⟩
  · exact Or.inl ⟨[0, 4, 2, 1, 3],by decide +kernel⟩
  · exact C45Q3Four0_0_1000.select
  · exact Or.inl ⟨[0, 4, 5, 2, 3],by decide +kernel⟩
  · exact C45Q3Four0_0_1010.select
  · exact Or.inl ⟨[0, 4, 5, 2, 3],by decide +kernel⟩
  · exact Or.inl ⟨[0, 4, 2, 1, 3],by decide +kernel⟩
  · exact Or.inl ⟨[0, 4, 2, 1, 3],by decide +kernel⟩
  · exact Or.inl ⟨[0, 4, 2, 1, 3],by decide +kernel⟩
  · exact Or.inl ⟨[0, 4, 2, 1, 3],by decide +kernel⟩
  · exact C45Q3Four0_1_0000.select
  · exact C45Q3Four0_1_0001.select
  · exact C45Q3Four0_1_0010.select
  · exact C45Q3Four0_1_0011.select
  · exact C45Q3Four0_1_0100.select
  · exact Or.inr ⟨⟨[0, 1, 2, 4, 5],[0, 1, 2, 3, 4, 5],[((0,1),[some 0, none, some 1, some 2, some 3]), ((0,2),[some 0, none, some 2, some 1, some 3]), ((0,4),[some 0, none, some 4, some 5, some 3]), ((0,5),[some 0, none, some 5, some 4, some 3]), ((1,2),[some 0, some 1, none, some 2, some 3]), ((1,4),[some 0, some 1, none, some 4, some 3]), ((1,5),[some 0, some 1, none, some 5, some 3]), ((2,4),[some 0, some 1, some 2, none, some 4, some 3]), ((2,5),[some 0, some 1, some 2, none, some 5, some 3]), ((4,5),[some 0, some 4, none, some 5, some 3])],[]⟩,by decide +kernel,Or.inl (by decide +kernel)⟩
  · exact C45Q3Four0_1_0110.select
  · exact Or.inr ⟨⟨[0, 1, 2, 4, 5],[0, 1, 2, 3, 4, 5],[((0,1),[some 0, none, some 1, some 2, some 3]), ((0,2),[some 0, none, some 2, some 1, some 3]), ((0,4),[some 0, none, some 4, some 5, some 3]), ((0,5),[some 0, none, some 5, some 4, some 3]), ((1,2),[some 0, some 1, none, some 2, some 3]), ((1,4),[some 0, some 1, none, some 4, some 3]), ((1,5),[some 0, some 1, none, some 5, some 3]), ((2,4),[some 0, some 1, some 2, none, some 4, some 3]), ((2,5),[some 0, some 1, some 2, none, some 5, some 3]), ((4,5),[some 0, some 4, none, some 5, some 3])],[]⟩,by decide +kernel,Or.inl (by decide +kernel)⟩
  · exact C45Q3Four0_1_1000.select
  · exact Or.inr ⟨⟨[1, 2, 3, 4, 5],[0, 1, 2, 3, 4, 5],[((1,2),[some 0, some 1, none, some 2, some 3]), ((1,3),[some 0, some 2, some 1, none, some 3]), ((1,4),[some 0, some 1, none, some 4, some 3]), ((1,5),[some 0, some 1, none, some 5, some 3]), ((2,3),[some 0, some 1, some 2, none, some 3]), ((2,4),[some 0, some 1, some 2, none, some 4, some 3]), ((2,5),[some 0, some 1, some 2, none, some 5, some 3]), ((3,4),[some 0, some 5, some 4, none, some 3]), ((3,5),[some 0, some 4, some 5, none, some 3]), ((4,5),[some 0, some 4, none, some 5, some 3])],[]⟩,by decide +kernel,Or.inl (by decide +kernel)⟩
  · exact C45Q3Four0_1_1010.select
  · exact Or.inr ⟨⟨[1, 2, 3, 4, 5],[0, 1, 2, 3, 4, 5],[((1,2),[some 0, some 1, none, some 2, some 3]), ((1,3),[some 0, some 2, some 1, none, some 3]), ((1,4),[some 0, some 1, none, some 4, some 3]), ((1,5),[some 0, some 1, none, some 5, some 3]), ((2,3),[some 0, some 1, some 2, none, some 3]), ((2,4),[some 0, some 1, some 2, none, some 4, some 3]), ((2,5),[some 0, some 1, some 2, none, some 5, some 3]), ((3,4),[some 0, some 5, some 4, none, some 3]), ((3,5),[some 0, some 4, some 5, none, some 3]), ((4,5),[some 0, some 4, none, some 5, some 3])],[]⟩,by decide +kernel,Or.inl (by decide +kernel)⟩
  · exact C45Q3Four0_1_1100.select
  · exact Or.inr ⟨⟨[0, 1, 2, 4, 5],[0, 1, 2, 3, 4, 5],[((0,1),[some 0, none, some 1, some 2, some 3]), ((0,2),[some 0, none, some 2, some 1, some 3]), ((0,4),[some 0, none, some 4, some 5, some 3]), ((0,5),[some 0, none, some 5, some 4, some 3]), ((1,2),[some 0, some 1, none, some 2, some 3]), ((1,4),[some 0, some 1, none, some 4, some 3]), ((1,5),[some 0, some 1, none, some 5, some 3]), ((2,4),[some 0, some 1, some 2, none, some 4, some 3]), ((2,5),[some 0, some 1, some 2, none, some 5, some 3]), ((4,5),[some 0, some 4, none, some 5, some 3])],[]⟩,by decide +kernel,Or.inl (by decide +kernel)⟩
  · exact C45Q3Four0_1_1110.select
  · exact Or.inr ⟨⟨[0, 1, 2, 4, 5],[0, 1, 2, 3, 4, 5],[((0,1),[some 0, none, some 1, some 2, some 3]), ((0,2),[some 0, none, some 2, some 1, some 3]), ((0,4),[some 0, none, some 4, some 5, some 3]), ((0,5),[some 0, none, some 5, some 4, some 3]), ((1,2),[some 0, some 1, none, some 2, some 3]), ((1,4),[some 0, some 1, none, some 4, some 3]), ((1,5),[some 0, some 1, none, some 5, some 3]), ((2,4),[some 0, some 1, some 2, none, some 4, some 3]), ((2,5),[some 0, some 1, some 2, none, some 5, some 3]), ((4,5),[some 0, some 4, none, some 5, some 3])],[]⟩,by decide +kernel,Or.inl (by decide +kernel)⟩
  · exact C45Q3Four0_2_0000.select
  · exact Or.inl ⟨[0, 1, 4, 5, 3],by decide +kernel⟩
  · exact C45Q3Four0_2_0010.select
  · exact Or.inl ⟨[0, 1, 4, 5, 3],by decide +kernel⟩
  · exact C45Q3Four0_2_0100.select
  · exact Or.inl ⟨[0, 1, 4, 5, 3],by decide +kernel⟩
  · exact C45Q3Four0_2_0110.select
  · exact Or.inl ⟨[0, 1, 4, 5, 3],by decide +kernel⟩
  · exact Or.inl ⟨[0, 2, 1, 4, 3],by decide +kernel⟩
  · exact Or.inl ⟨[0, 1, 4, 5, 3],by decide +kernel⟩
  · exact Or.inl ⟨[0, 2, 1, 4, 3],by decide +kernel⟩
  · exact Or.inl ⟨[0, 1, 4, 5, 3],by decide +kernel⟩
  · exact Or.inl ⟨[0, 2, 1, 4, 3],by decide +kernel⟩
  · exact Or.inl ⟨[0, 1, 4, 5, 3],by decide +kernel⟩
  · exact Or.inl ⟨[0, 2, 1, 4, 3],by decide +kernel⟩
  · exact Or.inl ⟨[0, 1, 4, 5, 3],by decide +kernel⟩

theorem mixed (mirror a b d : Bool) : Choice.{u} (C45Q3FanExecute.mixedEdges mirror a b d) := by
  cases mirror <;> cases a <;> cases b <;> cases d
  · exact C45Q3Four1_0_0000.select
  · exact Or.inl ⟨[0, 1, 2, 4, 5, 3],by decide +kernel⟩
  · exact C45Q3Four1_0_0100.select
  · exact Or.inl ⟨[0, 1, 2, 4, 5, 3],by decide +kernel⟩
  · exact C45Q3Four1_0_1000.select
  · exact Or.inl ⟨[0, 1, 2, 4, 5, 3],by decide +kernel⟩
  · exact C45Q3Four1_0_1100.select
  · exact Or.inl ⟨[0, 1, 2, 4, 5, 3],by decide +kernel⟩
  · exact C45Q3Four1_1_0000.select
  · exact Or.inl ⟨[0, 1, 4, 5, 3],by decide +kernel⟩
  · exact C45Q3Four1_1_0100.select
  · exact Or.inl ⟨[0, 1, 4, 5, 3],by decide +kernel⟩
  · exact C45Q3Four1_1_1000.select
  · exact Or.inl ⟨[0, 1, 4, 5, 3],by decide +kernel⟩
  · exact C45Q3Four1_1_1100.select
  · exact Or.inl ⟨[0, 1, 4, 5, 3],by decide +kernel⟩

end Erdos556External.C45Q3FanChoices
