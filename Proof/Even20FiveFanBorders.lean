module
import all Even20FanTree

namespace Erdos556External.Even20FiveFanBorders
open Odd35LowPattern Odd34FanData Odd29FanData Even20FanTree
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 15000000

def shape0 : Shape 5 := ⟨0, {(1, 3), (1, 4), (1, 5)}, 0, 2, some none, some none⟩
def plan0 : Plan 5 :=
  .cover ⟨[1, 3, 4, 6], [1, 0, 6, 2, 3, 4],
    [((1, 3), [some 0, some 1, none, some 3, some 2, some 4, some 5]), ((1, 4), [some 0, some 1, none, some 4, some 3, some 2, some 5]), ((1, 6), [some 0, some 1, none, some 6, some 2, some 4, some 5]), ((3, 4), [some 0, some 1, some 2, some 3, none, some 4, some 5]), ((3, 6), [some 0, some 2, some 6, none, some 3, some 4, some 5]), ((4, 6), [some 0, some 1, some 2, some 6, none, some 4, some 5])],
    [((6, 7), [0, 6, 7, 2, 3, 4, 5])]⟩
theorem checked0 : check (Bounds.fromShape shape0) plan0=true := by decide +kernel

def shape1 : Shape 5 := ⟨0, {(0, 2), (2, 4), (2, 5)}, 1, 3, some none, some none⟩
def plan1 : Plan 5 :=
  .cover ⟨[2, 4, 5, 6], [2, 1, 5, 4, 3, 6],
    [((2, 4), [some 0, some 1, some 3, some 2, none, some 4, some 5]), ((2, 5), [some 0, some 1, some 4, some 3, some 2, none, some 5]), ((2, 6), [some 0, some 1, some 2, none, some 6, some 3, some 4, some 5]), ((4, 5), [some 0, some 1, some 2, some 3, some 4, none, some 5]), ((4, 6), [some 0, some 1, some 3, some 6, none, some 4, some 5]), ((5, 6), [some 0, some 1, some 2, some 3, some 6, none, some 5])],
    [((6, 7), [0, 1, 6, 7, 3, 4, 5])]⟩
theorem checked1 : check (Bounds.fromShape shape1) plan1=true := by decide +kernel

def shape2 : Shape 5 := ⟨1, {(0, 2), (2, 4), (2, 5)}, 1, 3, some none, some none⟩
def plan2 : Plan 5 :=
  .cover ⟨[2, 4, 5, 6], [2, 1, 6, 3, 4, 5],
    [((2, 4), [some 0, some 1, some 2, none, some 4, some 3, some 5]), ((2, 5), [some 0, some 1, some 6, some 3, some 2, none, some 5]), ((2, 6), [some 0, some 1, some 2, none, some 6, some 3, some 5]), ((4, 5), [some 0, some 1, some 2, some 3, some 4, none, some 5]), ((4, 6), [some 0, some 1, some 3, some 6, none, some 4, some 5]), ((5, 6), [some 0, some 1, some 2, some 3, some 6, none, some 5])],
    [((6, 7), [0, 1, 6, 7, 3, 4, 5])]⟩
theorem checked2 : check (Bounds.fromShape shape2) plan2=true := by decide +kernel

end Erdos556External.Even20FiveFanBorders
