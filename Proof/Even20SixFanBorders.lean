module
import all Even20FanTree

namespace Erdos556External.Even20SixFanBorders
open Odd35LowPattern Odd34FanData Odd29FanData Even20FanTree
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 15000000

def shape0 : Shape 6 := ⟨0, {(0, 2), (2, 4), (2, 5), (2, 6)}, 1, 3, some none, some none⟩
def plan0 : Plan 6 :=
  .branch (0, 3)
    (.cover ⟨[2, 3, 7, 8], [2, 1, 7, 3, 8],
      [((2, 3), [some 0, some 1, some 2, none, some 3, some 4, some 5, some 6]), ((2, 7), [some 0, some 1, some 2, none, some 7, some 3, some 4, some 5, some 6]), ((2, 8), [some 0, some 1, some 2, none, some 8, some 3, some 4, some 5, some 6]), ((3, 7), [some 0, some 1, some 7, none, some 3, some 4, some 5, some 6]), ((3, 8), [some 0, some 1, some 8, none, some 3, some 4, some 5, some 6]), ((7, 8), [some 0, some 1, some 7, none, some 8, some 3, some 4, some 5, some 6])],
      [((7, 8), [0, 1, 7, 8, 3, 4, 5, 6])]⟩)
    (.cover ⟨[2, 4, 5, 6, 7], [2, 1, 6, 5, 4, 3, 7],
      [((2, 4), [some 0, some 1, some 3, some 2, none, some 4, some 5, some 6]), ((2, 5), [some 0, some 1, some 4, some 3, some 2, none, some 5, some 6]), ((2, 6), [some 0, some 1, some 5, some 4, some 3, some 2, none, some 6]), ((2, 7), [some 0, some 3, some 2, none, some 7, some 1, some 5, some 6]), ((4, 5), [some 0, some 1, some 2, some 3, some 4, none, some 5, some 6]), ((4, 6), [some 0, some 3, some 2, some 1, some 5, some 4, none, some 6]), ((4, 7), [some 0, some 1, some 3, some 7, none, some 4, some 5, some 6]), ((5, 6), [some 0, some 1, some 2, some 3, some 4, some 5, none, some 6]), ((5, 7), [some 0, some 1, some 2, some 3, some 7, none, some 5, some 6]), ((6, 7), [some 0, some 1, some 5, some 4, some 3, some 7, none, some 6])],
      []⟩)
theorem checked0 : check (Bounds.fromShape shape0) plan0=true := by decide +kernel

def shape1 : Shape 6 := ⟨1, {(0, 2), (2, 4), (2, 5), (2, 6)}, 1, 3, some none, some none⟩
def plan1 : Plan 6 :=
  .branch (0, 4)
    (.cover ⟨[2, 4, 5, 7], [2, 1, 7, 3, 4, 5],
      [((2, 4), [some 0, some 1, some 2, none, some 4, some 3, some 5, some 6]), ((2, 5), [some 0, some 1, some 2, none, some 5, some 4, some 3, some 6]), ((2, 7), [some 0, some 1, some 2, none, some 7, some 3, some 5, some 6]), ((4, 5), [some 0, some 1, some 2, some 3, some 4, none, some 5, some 6]), ((4, 7), [some 0, some 1, some 3, some 7, none, some 4, some 5, some 6]), ((5, 7), [some 0, some 1, some 2, some 3, some 7, none, some 5, some 6])],
      [((7, 8), [0, 1, 7, 8, 3, 4, 5, 6])]⟩)
    (.cover ⟨[1, 2, 4, 5, 6], [1, 2, 3, 4, 5, 6],
      [((1, 2), [some 0, some 1, none, some 2, some 3, some 4, some 5, some 6]), ((1, 4), [some 0, some 3, some 2, some 1, none, some 4, some 5, some 6]), ((1, 5), [some 0, some 4, some 3, some 2, some 1, none, some 5, some 6]), ((1, 6), [some 0, some 4, some 5, some 3, some 2, some 1, none, some 6]), ((2, 4), [some 0, some 1, some 2, none, some 4, some 3, some 5, some 6]), ((2, 5), [some 0, some 1, some 2, none, some 5, some 4, some 3, some 6]), ((2, 6), [some 0, some 4, some 3, some 7, some 1, some 2, none, some 6]), ((4, 5), [some 0, some 1, some 2, some 3, some 4, none, some 5, some 6]), ((4, 6), [some 0, some 1, some 2, some 3, some 5, some 4, none, some 6]), ((5, 6), [some 0, some 1, some 2, some 3, some 4, some 5, none, some 6])],
      []⟩)
theorem checked1 : check (Bounds.fromShape shape1) plan1=true := by decide +kernel

def shape2 : Shape 6 := ⟨1, {(0, 3), (1, 3), (3, 5), (3, 6)}, 2, 4, some none, some none⟩
def plan2 : Plan 6 :=
  .branch (0, 5)
    (.cover ⟨[0, 1, 3, 7], [0, 1, 2, 3, 4, 7],
      [((0, 1), [some 0, none, some 1, some 2, some 3, some 4, some 5, some 6]), ((0, 3), [some 0, none, some 3, some 2, some 7, some 4, some 5, some 6]), ((0, 7), [some 0, none, some 7, some 2, some 3, some 4, some 5, some 6]), ((1, 3), [some 0, some 1, none, some 3, some 2, some 4, some 5, some 6]), ((1, 7), [some 0, some 1, none, some 7, some 2, some 4, some 5, some 6]), ((3, 7), [some 0, some 2, some 3, none, some 7, some 4, some 5, some 6])],
      [((7, 8), [0, 1, 2, 7, 8, 4, 5, 6])]⟩)
    (.cover ⟨[1, 3, 4, 5, 7], [1, 0, 5, 2, 3, 4, 7],
      [((1, 3), [some 0, some 1, none, some 3, some 2, some 4, some 5, some 6]), ((1, 4), [some 0, some 1, none, some 4, some 3, some 2, some 5, some 6]), ((1, 5), [some 0, some 1, none, some 5, some 4, some 3, some 2, some 6]), ((1, 7), [some 0, some 1, none, some 7, some 2, some 4, some 5, some 6]), ((3, 4), [some 0, some 1, some 2, some 3, none, some 4, some 5, some 6]), ((3, 5), [some 0, some 1, some 2, some 4, some 3, none, some 5, some 6]), ((3, 7), [some 0, some 2, some 3, none, some 7, some 4, some 5, some 6]), ((4, 5), [some 0, some 1, some 2, some 3, some 4, none, some 5, some 6]), ((4, 7), [some 0, some 1, some 2, some 7, none, some 4, some 5, some 6]), ((5, 7), [some 0, some 1, some 2, some 4, some 7, none, some 5, some 6])],
      []⟩)
theorem checked2 : check (Bounds.fromShape shape2) plan2=true := by decide +kernel

end Erdos556External.Even20SixFanBorders
