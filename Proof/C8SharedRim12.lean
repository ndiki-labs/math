module
import all C8RimCover

namespace Erdos556External.C8MixedRimCover
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def sharedRows12 : List (C8RimCover.Row 12) := [
  ([(1,7),(6,8),(3,11)],[((1,7),(6,8),C8RimCover.word 1 2 3 4 5 6 8 7),((1,7),(3,11),C8RimCover.word 1 2 3 11 10 9 8 7),((6,8),(3,11),C8RimCover.word 3 4 5 6 8 9 10 11)]),
  ([(2,8),(7,9),(0,4)],[((2,8),(7,9),C8RimCover.word 2 3 4 5 6 7 9 8),((2,8),(0,4),C8RimCover.word 0 1 2 8 7 6 5 4),((7,9),(0,4),C8RimCover.word 4 5 6 7 9 10 11 0)]),
  ([(3,9),(2,4),(7,11)],[((3,9),(2,4),C8RimCover.word 2 3 9 8 7 6 5 4),((3,9),(7,11),C8RimCover.word 3 4 5 6 7 11 10 9),((2,4),(7,11),C8RimCover.word 4 5 6 7 11 0 1 2)]),
  ([(8,11),(2,11),(2,5),(5,8)],[((8,11),(2,11),C8RimCover.word 2 3 4 5 6 7 8 11),((8,11),(2,5),C8RimCover.word 5 6 7 8 11 0 1 2),((8,11),(5,8),C8RimCover.word 11 0 1 2 3 4 5 8),((2,11),(2,5),C8RimCover.word 5 6 7 8 9 10 11 2),((2,11),(5,8),C8RimCover.word 2 3 4 5 8 9 10 11),((2,5),(5,8),C8RimCover.word 8 9 10 11 0 1 2 5)]),
  ([(0,9),(0,3),(6,9),(3,6)],[((0,9),(0,3),C8RimCover.word 3 4 5 6 7 8 9 0),((0,9),(6,9),C8RimCover.word 0 1 2 3 4 5 6 9),((0,9),(3,6),C8RimCover.word 0 1 2 3 6 7 8 9),((0,3),(6,9),C8RimCover.word 3 4 5 6 9 10 11 0),((0,3),(3,6),C8RimCover.word 6 7 8 9 10 11 0 3),((6,9),(3,6),C8RimCover.word 9 10 11 0 1 2 3 6)]),
  ([(1,10),(7,10),(1,4),(4,7)],[((1,10),(7,10),C8RimCover.word 1 2 3 4 5 6 7 10),((1,10),(1,4),C8RimCover.word 4 5 6 7 8 9 10 1),((1,10),(4,7),C8RimCover.word 1 2 3 4 7 8 9 10),((7,10),(1,4),C8RimCover.word 4 5 6 7 10 11 0 1),((7,10),(4,7),C8RimCover.word 10 11 0 1 2 3 4 7),((1,4),(4,7),C8RimCover.word 7 8 9 10 11 0 1 4)]),
  ([(0,10),(5,11),(3,7)],[((0,10),(5,11),C8RimCover.word 0 1 2 3 4 5 11 10),((0,10),(3,7),C8RimCover.word 0 1 2 3 7 8 9 10),((5,11),(3,7),C8RimCover.word 3 4 5 11 10 9 8 7)]),
  ([(3,5),(4,10),(0,8)],[((3,5),(4,10),C8RimCover.word 3 4 10 9 8 7 6 5),((3,5),(0,8),C8RimCover.word 0 1 2 3 5 6 7 8),((4,10),(0,8),C8RimCover.word 0 1 2 3 4 10 9 8)]),
  ([(1,11),(0,6),(4,8)],[((1,11),(0,6),C8RimCover.word 0 1 11 10 9 8 7 6),((1,11),(4,8),C8RimCover.word 1 2 3 4 8 9 10 11),((0,6),(4,8),C8RimCover.word 0 1 2 3 4 8 7 6)]),
  ([(4,6),(1,9),(6,10)],[((4,6),(1,9),C8RimCover.word 1 2 3 4 6 7 8 9),((4,6),(6,10),C8RimCover.word 10 11 0 1 2 3 4 6),((1,9),(6,10),C8RimCover.word 1 2 3 4 5 6 10 9)]),
  ([(5,7),(1,5),(2,10)],[((5,7),(1,5),C8RimCover.word 7 8 9 10 11 0 1 5),((5,7),(2,10),C8RimCover.word 2 3 4 5 7 8 9 10),((1,5),(2,10),C8RimCover.word 1 2 10 9 8 7 6 5)]),
  ([(9,11),(5,9),(2,6)],[((9,11),(5,9),C8RimCover.word 11 0 1 2 3 4 5 9),((9,11),(2,6),C8RimCover.word 6 7 8 9 11 0 1 2),((5,9),(2,6),C8RimCover.word 2 3 4 5 9 8 7 6)]),
  ([(0,2)],[]),
  ([(1,3)],[]),
  ([(8,10)],[]),
]
theorem sharedCheck12 : C8RimCover.check sharedRows12 27 := by decide +kernel

end Erdos556External.C8MixedRimCover
