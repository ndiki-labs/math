module
import all C8RimCover

namespace Erdos556External.C8MixedRimCover
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def sharedRows13 : List (C8RimCover.Row 13) := [
  ([(10,12),(0,5),(3,8)],[((10,12),(0,5),C8RimCover.word 5 6 7 8 9 10 12 0),((10,12),(3,8),C8RimCover.word 8 9 10 12 0 1 2 3),((0,5),(3,8),C8RimCover.word 0 1 2 3 8 7 6 5)]),
  ([(1,12),(1,6),(4,9)],[((1,12),(1,6),C8RimCover.word 6 7 8 9 10 11 12 1),((1,12),(4,9),C8RimCover.word 1 2 3 4 9 10 11 12),((1,6),(4,9),C8RimCover.word 1 2 3 4 9 8 7 6)]),
  ([(0,11),(2,7),(5,10)],[((0,11),(2,7),C8RimCover.word 0 1 2 7 8 9 10 11),((0,11),(5,10),C8RimCover.word 0 1 2 3 4 5 10 11),((2,7),(5,10),C8RimCover.word 2 3 4 5 10 9 8 7)]),
  ([(6,8),(0,8),(3,11)],[((6,8),(0,8),C8RimCover.word 0 1 2 3 4 5 6 8),((6,8),(3,11),C8RimCover.word 3 4 5 6 8 9 10 11),((0,8),(3,11),C8RimCover.word 0 1 2 3 11 10 9 8)]),
  ([(9,11),(4,12)],[((9,11),(4,12),C8RimCover.word 4 5 6 7 8 9 11 12)]),
  ([(8,10),(2,10)],[((8,10),(2,10),C8RimCover.word 2 3 4 5 6 7 8 10)]),
  ([(2,4),(7,12)],[((2,4),(7,12),C8RimCover.word 4 5 6 7 12 0 1 2)]),
  ([(7,9),(1,9)],[((7,9),(1,9),C8RimCover.word 1 2 3 4 5 6 7 9)]),
  ([(1,3),(6,11)],[((1,3),(6,11),C8RimCover.word 3 4 5 6 11 12 0 1)]),
  ([(5,7)],[]),
  ([(0,2)],[]),
  ([(3,5)],[]),
  ([(4,6)],[]),
  ([(2,12),(2,6),(5,9)],[((2,12),(2,6),C8RimCover.word 6 7 8 9 10 11 12 2),((2,12),(5,9),C8RimCover.word 2 3 4 5 9 10 11 12),((2,6),(5,9),C8RimCover.word 2 3 4 5 9 8 7 6)]),
  ([(1,11),(7,11),(4,8)],[((1,11),(7,11),C8RimCover.word 1 2 3 4 5 6 7 11),((1,11),(4,8),C8RimCover.word 1 2 3 4 8 9 10 11),((7,11),(4,8),C8RimCover.word 4 5 6 7 11 10 9 8)]),
  ([(4,7),(3,12),(0,9)],[((4,7),(3,12),C8RimCover.word 3 4 7 8 9 10 11 12),((4,7),(0,9),C8RimCover.word 0 1 2 3 4 7 8 9),((3,12),(0,9),C8RimCover.word 0 1 2 3 12 11 10 9)]),
  ([(6,9),(0,4),(1,10)],[((6,9),(0,4),C8RimCover.word 4 5 6 9 10 11 12 0),((6,9),(1,10),C8RimCover.word 1 2 3 4 5 6 9 10),((0,4),(1,10),C8RimCover.word 1 2 3 4 0 12 11 10)]),
  ([(9,12),(1,5)],[((9,12),(1,5),C8RimCover.word 5 6 7 8 9 12 0 1)]),
  ([(5,8),(2,11),(8,12)],[((5,8),(2,11),C8RimCover.word 2 3 4 5 8 9 10 11),((5,8),(8,12),C8RimCover.word 12 0 1 2 3 4 5 8),((2,11),(8,12),C8RimCover.word 8 9 10 11 2 1 0 12)]),
  ([(0,3),(6,10),(3,7)],[((0,3),(6,10),C8RimCover.word 3 4 5 6 10 11 12 0),((0,3),(3,7),C8RimCover.word 7 8 9 10 11 12 0 3),((6,10),(3,7),C8RimCover.word 3 4 5 6 10 9 8 7)]),
  ([(0,10)],[]),
  ([(1,4)],[]),
  ([(7,10)],[]),
  ([(3,6)],[]),
  ([(2,5)],[]),
  ([(8,11)],[]),
]
theorem sharedCheck13 : C8RimCover.check sharedRows13 39 := by decide +kernel

end Erdos556External.C8MixedRimCover
