module
import all Odd31FanRule

namespace Erdos556External.Even20FiveFanCertificate
open Odd35LowPattern Odd34FanData Odd31FanRule
set_option autoImplicit false

private def directs : List (DirectRule 5) := [
  ⟨[(0,6),(1,2),(1,3),(2,6),(3,4),(4,5),(6,0),(2,1),(3,1),(6,2),(4,3),(5,4)], [0, 6, 2, 1, 3, 4, 5]⟩,
  ⟨[(0,1),(1,2),(2,4),(3,4),(3,6),(5,6),(1,0),(2,1),(4,2),(4,3),(6,3),(6,5)], [0, 1, 2, 4, 3, 6, 5]⟩,
  ⟨[(0,2),(1,2),(1,6),(3,4),(3,6),(4,5),(2,0),(2,1),(6,1),(4,3),(6,3),(5,4)], [0, 2, 1, 6, 3, 4, 5]⟩,
  ⟨[(0,1),(1,2),(2,6),(3,4),(3,5),(4,6),(1,0),(2,1),(6,2),(4,3),(5,3),(6,4)], [0, 1, 2, 6, 4, 3, 5]⟩,
  ⟨[(0,1),(1,4),(2,3),(2,6),(3,4),(5,6),(1,0),(4,1),(3,2),(6,2),(4,3),(6,5)], [0, 1, 4, 3, 2, 6, 5]⟩,
  ⟨[(0,7),(1,2),(1,4),(2,3),(3,7),(4,5),(7,0),(2,1),(4,1),(3,2),(7,3),(5,4)], [0, 7, 3, 2, 1, 4, 5]⟩,
  ⟨[(0,1),(1,3),(2,3),(2,6),(4,5),(4,6),(1,0),(3,1),(3,2),(6,2),(5,4),(6,4)], [0, 1, 3, 2, 6, 4, 5]⟩,
  ⟨[(0,1),(1,6),(2,3),(2,4),(3,6),(4,5),(1,0),(6,1),(3,2),(4,2),(6,3),(5,4)], [0, 1, 6, 3, 2, 4, 5]⟩,
  ⟨[(0,6),(1,4),(1,5),(2,3),(2,6),(3,4),(6,0),(4,1),(5,1),(3,2),(6,2),(4,3)], [0, 6, 2, 3, 4, 1, 5]⟩,
  ⟨[(0,4),(1,2),(1,4),(2,3),(3,6),(5,6),(4,0),(2,1),(4,1),(3,2),(6,3),(6,5)], [0, 4, 1, 2, 3, 6, 5]⟩,
  ⟨[(0,1),(1,6),(2,3),(2,5),(3,4),(4,6),(1,0),(6,1),(3,2),(5,2),(4,3),(6,4)], [0, 1, 6, 4, 3, 2, 5]⟩,
  ⟨[(0,7),(1,2),(1,5),(2,3),(3,4),(4,7),(7,0),(2,1),(5,1),(3,2),(4,3),(7,4)], [0, 7, 4, 3, 2, 1, 5]⟩,
  ⟨[(0,4),(1,2),(1,7),(2,3),(3,4),(5,7),(4,0),(2,1),(7,1),(3,2),(4,3),(7,5)], [0, 4, 3, 2, 1, 7, 5]⟩,
  ⟨[(0,6),(2,3),(2,7),(3,4),(4,6),(5,7),(6,0),(3,2),(7,2),(4,3),(6,4),(7,5)], [0, 6, 4, 3, 2, 7, 5]⟩,
  ⟨[(0,4),(1,2),(1,3),(2,6),(3,4),(5,6),(4,0),(2,1),(3,1),(6,2),(4,3),(6,5)], [0, 4, 3, 1, 2, 6, 5]⟩,
  ⟨[(0,7),(1,2),(1,6),(2,3),(3,7),(5,6),(7,0),(2,1),(6,1),(3,2),(7,3),(6,5)], [0, 7, 3, 2, 1, 6, 5]⟩,
  ⟨[(0,1),(1,2),(2,4),(3,4),(3,7),(5,7),(1,0),(2,1),(4,2),(4,3),(7,3),(7,5)], [0, 1, 2, 4, 3, 7, 5]⟩,
  ⟨[(0,6),(1,2),(1,4),(2,3),(3,6),(4,5),(6,0),(2,1),(4,1),(3,2),(6,3),(5,4)], [0, 6, 3, 2, 1, 4, 5]⟩,
  ⟨[(0,3),(1,2),(1,6),(2,3),(4,5),(4,6),(3,0),(2,1),(6,1),(3,2),(5,4),(6,4)], [0, 3, 2, 1, 6, 4, 5]⟩,
  ⟨[(0,1),(1,4),(2,3),(2,7),(3,4),(5,7),(1,0),(4,1),(3,2),(7,2),(4,3),(7,5)], [0, 1, 4, 3, 2, 7, 5]⟩,
  ⟨[(0,1),(1,3),(2,4),(2,6),(3,4),(5,6),(1,0),(3,1),(4,2),(6,2),(4,3),(6,5)], [0, 1, 3, 4, 2, 6, 5]⟩,
  ⟨[(0,7),(1,2),(1,3),(2,4),(3,7),(4,5),(7,0),(2,1),(3,1),(4,2),(7,3),(5,4)], [0, 7, 3, 1, 2, 4, 5]⟩,
  ⟨[(0,7),(2,3),(2,6),(3,4),(4,7),(5,6),(7,0),(3,2),(6,2),(4,3),(7,4),(6,5)], [0, 7, 4, 3, 2, 6, 5]⟩,
  ⟨[(0,6),(1,2),(1,5),(2,3),(3,4),(4,6),(6,0),(2,1),(5,1),(3,2),(4,3),(6,4)], [0, 6, 4, 3, 2, 1, 5]⟩,
  ⟨[(0,4),(1,2),(1,6),(2,3),(3,4),(5,6),(4,0),(2,1),(6,1),(3,2),(4,3),(6,5)], [0, 4, 3, 2, 1, 6, 5]⟩,
  ⟨[(0,6),(1,2),(1,7),(2,3),(3,6),(5,7),(6,0),(2,1),(7,1),(3,2),(6,3),(7,5)], [0, 6, 3, 2, 1, 7, 5]⟩,
  ⟨[(0,7),(1,2),(1,3),(2,7),(3,4),(4,5),(7,0),(2,1),(3,1),(7,2),(4,3),(5,4)], [0, 7, 2, 1, 3, 4, 5]⟩,
  ⟨[(0,6),(1,2),(1,5),(2,4),(3,4),(3,6),(6,0),(2,1),(5,1),(4,2),(4,3),(6,3)], [0, 6, 3, 4, 2, 1, 5]⟩,
  ⟨[(0,1),(1,6),(2,3),(2,4),(3,5),(4,6),(1,0),(6,1),(3,2),(4,2),(5,3),(6,4)], [0, 1, 6, 4, 2, 3, 5]⟩,
  ⟨[(0,2),(1,3),(1,6),(2,3),(4,5),(4,6),(2,0),(3,1),(6,1),(3,2),(5,4),(6,4)], [0, 2, 3, 1, 6, 4, 5]⟩
]

set_option maxHeartbeats 0 in
private def payments : List (PayRule 5) := [
  ⟨[(0,1),(0,6),(1,2),(2,3),(2,6),(2,7),(3,4),(4,5),(4,6),(1,0),(6,0),(2,1),(3,2),(6,2),(7,2),(4,3),(5,4),(6,4)], ⟨[0, 1, 3, 6, 7], [1, 0, 6, 4, 3, 2, 7], [((0,1),[some 0,none,some 1,some 2,some 3,some 4,some 5]),((0,3),[some 0,none,some 3,some 2,some 6,some 4,some 5]),((0,6),[some 0,none,some 6,some 2,some 3,some 4,some 5]),((0,7),[some 0,none,some 7,some 2,some 3,some 4,some 5]),((1,3),[some 0,some 6,some 2,some 1,none,some 3,some 4,some 5]),((1,6),[some 0,some 6,none,some 1,some 2,some 3,some 4,some 5]),((1,7),[some 0,some 1,none,some 7,some 2,some 3,some 4,some 5]),((3,6),[some 0,some 1,some 2,some 6,none,some 3,some 4,some 5]),((3,7),[some 0,some 1,some 2,some 7,none,some 3,some 4,some 5]),((6,7),[some 0,some 6,none,some 7,some 2,some 3,some 4,some 5])], []⟩⟩,
  ⟨[(0,1),(1,2),(1,6),(2,3),(3,4),(3,6),(4,5),(5,6),(1,0),(2,1),(6,1),(3,2),(4,3),(6,3),(5,4),(6,5)], ⟨[0, 1, 2, 4, 6], [0, 1, 2, 3, 4, 5, 6], [((0,1),[some 0,none,some 1,some 2,some 3,some 4,some 5]),((0,2),[some 0,none,some 2,some 1,some 6,some 3,some 4,some 5]),((0,4),[some 0,none,some 4,some 3,some 2,some 1,some 6,some 5]),((0,6),[some 0,none,some 6,some 1,some 2,some 3,some 4,some 5]),((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,4),[some 0,some 1,none,some 4,some 3,some 6,some 5]),((1,6),[some 0,some 1,none,some 6,some 3,some 4,some 5]),((2,4),[some 0,some 1,some 6,some 3,some 2,none,some 4,some 5]),((2,6),[some 0,some 1,some 6,none,some 2,some 3,some 4,some 5]),((4,6),[some 0,some 1,some 2,some 3,some 6,none,some 4,some 5])], []⟩⟩,
  ⟨[(0,1),(0,7),(1,2),(2,3),(2,6),(2,7),(3,4),(4,5),(5,6),(1,0),(7,0),(2,1),(3,2),(6,2),(7,2),(4,3),(5,4),(6,5)], ⟨[0, 1, 4, 6, 7], [1, 0, 7, 2, 6, 5, 4], [((0,1),[some 0,none,some 1,some 2,some 3,some 4,some 5]),((0,4),[some 0,none,some 4,some 3,some 2,some 6,some 5]),((0,6),[some 0,none,some 6,some 2,some 3,some 4,some 5]),((0,7),[some 0,none,some 7,some 2,some 3,some 4,some 5]),((1,4),[some 0,some 7,some 2,some 1,none,some 4,some 5]),((1,6),[some 0,some 7,some 2,some 1,none,some 6,some 5]),((1,7),[some 0,some 7,none,some 1,some 2,some 6,some 5]),((4,6),[some 0,some 1,some 2,some 6,none,some 4,some 5]),((4,7),[some 0,some 1,some 2,some 7,none,some 4,some 5]),((6,7),[some 0,some 1,some 2,some 7,none,some 6,some 5])], []⟩⟩,
  ⟨[(0,1),(0,6),(1,2),(2,3),(3,4),(3,6),(4,5),(5,7),(1,0),(6,0),(2,1),(3,2),(4,3),(6,3),(5,4),(7,5)], ⟨[1, 2, 4, 6, 7], [2, 1, 0, 6, 3, 4, 5, 7], [((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,4),[some 0,some 6,some 3,some 2,some 1,none,some 4,some 5]),((1,6),[some 0,some 1,none,some 6,some 3,some 4,some 5]),((1,7),[some 0,some 6,some 3,some 2,some 1,none,some 7,some 5]),((2,4),[some 0,some 6,some 3,some 2,none,some 4,some 5]),((2,6),[some 0,some 6,none,some 2,some 3,some 4,some 5]),((2,7),[some 0,some 6,some 3,some 2,none,some 7,some 5]),((4,6),[some 0,some 1,some 2,some 3,some 6,none,some 4,some 5]),((4,7),[some 0,some 6,some 3,some 4,none,some 7,some 5]),((6,7),[some 0,some 1,some 2,some 3,some 6,none,some 7,some 5])], []⟩⟩,
  ⟨[(0,1),(1,2),(1,6),(2,3),(2,5),(3,4),(3,6),(4,5),(1,0),(2,1),(6,1),(3,2),(5,2),(4,3),(6,3),(5,4)], ⟨[0, 1, 2, 4, 6], [0, 1, 2, 5, 4, 3, 6], [((0,1),[some 0,none,some 1,some 2,some 3,some 4,some 5]),((0,2),[some 0,none,some 2,some 1,some 6,some 3,some 4,some 5]),((0,4),[some 0,none,some 4,some 3,some 6,some 1,some 2,some 5]),((0,6),[some 0,none,some 6,some 1,some 2,some 3,some 4,some 5]),((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,4),[some 0,some 1,none,some 4,some 3,some 2,some 5]),((1,6),[some 0,some 1,none,some 6,some 3,some 2,some 5]),((2,4),[some 0,some 1,some 6,some 3,some 4,none,some 2,some 5]),((2,6),[some 0,some 1,some 6,none,some 2,some 3,some 4,some 5]),((4,6),[some 0,some 1,some 6,none,some 4,some 3,some 2,some 5])], []⟩⟩,
  ⟨[(0,1),(0,3),(1,2),(2,3),(2,6),(2,7),(3,4),(4,5),(4,6),(4,7),(1,0),(3,0),(2,1),(3,2),(6,2),(7,2),(4,3),(5,4),(6,4),(7,4)], ⟨[0, 1, 3, 6, 7], [1, 0, 3, 2, 6, 4, 7], [((0,1),[some 0,none,some 1,some 2,some 6,some 4,some 5]),((0,3),[some 0,none,some 3,some 2,some 6,some 4,some 5]),((0,6),[some 0,none,some 6,some 2,some 3,some 4,some 5]),((0,7),[some 0,none,some 7,some 2,some 3,some 4,some 5]),((1,3),[some 0,some 3,none,some 1,some 2,some 6,some 4,some 5]),((1,6),[some 0,some 1,none,some 6,some 2,some 3,some 4,some 5]),((1,7),[some 0,some 1,none,some 7,some 2,some 3,some 4,some 5]),((3,6),[some 0,some 1,some 2,some 6,none,some 3,some 4,some 5]),((3,7),[some 0,some 1,some 2,some 7,none,some 3,some 4,some 5]),((6,7),[some 0,some 1,some 2,some 7,none,some 6,some 4,some 5])], []⟩⟩,
  ⟨[(0,1),(0,6),(1,2),(2,3),(2,6),(2,7),(3,4),(4,5),(5,7),(1,0),(6,0),(2,1),(3,2),(6,2),(7,2),(4,3),(5,4),(7,5)], ⟨[0, 1, 4, 6, 7], [1, 0, 6, 2, 7, 5, 4], [((0,1),[some 0,none,some 1,some 2,some 3,some 4,some 5]),((0,4),[some 0,none,some 4,some 3,some 2,some 7,some 5]),((0,6),[some 0,none,some 6,some 2,some 3,some 4,some 5]),((0,7),[some 0,none,some 7,some 2,some 3,some 4,some 5]),((1,4),[some 0,some 6,some 2,some 1,none,some 4,some 5]),((1,6),[some 0,some 6,none,some 1,some 2,some 7,some 5]),((1,7),[some 0,some 6,some 2,some 1,none,some 7,some 5]),((4,6),[some 0,some 1,some 2,some 6,none,some 4,some 5]),((4,7),[some 0,some 1,some 2,some 7,none,some 4,some 5]),((6,7),[some 0,some 1,some 2,some 6,none,some 7,some 5])], []⟩⟩,
  ⟨[(0,1),(0,7),(1,2),(2,3),(3,4),(3,7),(4,5),(5,6),(1,0),(7,0),(2,1),(3,2),(4,3),(7,3),(5,4),(6,5)], ⟨[1, 2, 4, 6, 7], [2, 1, 0, 7, 3, 4, 5, 6], [((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,4),[some 0,some 7,some 3,some 2,some 1,none,some 4,some 5]),((1,6),[some 0,some 7,some 3,some 2,some 1,none,some 6,some 5]),((1,7),[some 0,some 1,none,some 7,some 3,some 4,some 5]),((2,4),[some 0,some 7,some 3,some 2,none,some 4,some 5]),((2,6),[some 0,some 7,some 3,some 2,none,some 6,some 5]),((2,7),[some 0,some 7,none,some 2,some 3,some 4,some 5]),((4,6),[some 0,some 7,some 3,some 4,none,some 6,some 5]),((4,7),[some 0,some 1,some 2,some 3,some 7,none,some 4,some 5]),((6,7),[some 0,some 1,some 2,some 3,some 7,none,some 6,some 5])], []⟩⟩,
  ⟨[(0,1),(1,2),(1,3),(1,7),(2,3),(3,4),(3,7),(4,5),(5,7),(1,0),(2,1),(3,1),(7,1),(3,2),(4,3),(7,3),(5,4),(7,5)], ⟨[0, 1, 2, 4, 7], [0, 1, 2, 3, 4, 5, 7], [((0,1),[some 0,none,some 1,some 2,some 3,some 4,some 5]),((0,2),[some 0,none,some 2,some 1,some 3,some 4,some 5]),((0,4),[some 0,none,some 4,some 3,some 1,some 7,some 5]),((0,7),[some 0,none,some 7,some 1,some 3,some 4,some 5]),((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,4),[some 0,some 1,none,some 4,some 3,some 7,some 5]),((1,7),[some 0,some 1,none,some 7,some 3,some 4,some 5]),((2,4),[some 0,some 1,some 3,some 2,none,some 4,some 5]),((2,7),[some 0,some 1,some 3,some 2,none,some 7,some 5]),((4,7),[some 0,some 1,some 3,some 7,none,some 4,some 5])], []⟩⟩,
  ⟨[(0,6),(0,7),(1,2),(1,4),(2,3),(2,6),(2,7),(3,4),(4,5),(6,0),(7,0),(2,1),(4,1),(3,2),(6,2),(7,2),(4,3),(5,4)], ⟨[0, 1, 3, 6, 7], [1, 4, 3, 2, 6, 0, 7], [((0,1),[some 0,none,some 1,some 2,some 3,some 4,some 5]),((0,3),[some 0,none,some 3,some 2,some 1,some 4,some 5]),((0,6),[some 0,none,some 6,some 2,some 1,some 4,some 5]),((0,7),[some 0,none,some 7,some 2,some 1,some 4,some 5]),((1,3),[some 0,some 6,some 2,some 3,none,some 1,some 4,some 5]),((1,6),[some 0,some 7,some 2,some 6,none,some 1,some 4,some 5]),((1,7),[some 0,some 6,some 2,some 7,none,some 1,some 4,some 5]),((3,6),[some 0,some 6,none,some 3,some 2,some 1,some 4,some 5]),((3,7),[some 0,some 7,none,some 3,some 2,some 1,some 4,some 5]),((6,7),[some 0,some 7,none,some 6,some 2,some 1,some 4,some 5])], []⟩⟩,
  ⟨[(0,1),(0,7),(1,2),(2,3),(2,6),(2,7),(3,4),(4,5),(4,6),(1,0),(7,0),(2,1),(3,2),(6,2),(7,2),(4,3),(5,4),(6,4)], ⟨[0, 1, 3, 6, 7], [1, 0, 7, 2, 3, 4, 6], [((0,1),[some 0,none,some 1,some 2,some 3,some 4,some 5]),((0,3),[some 0,none,some 3,some 2,some 6,some 4,some 5]),((0,6),[some 0,none,some 6,some 2,some 3,some 4,some 5]),((0,7),[some 0,none,some 7,some 2,some 3,some 4,some 5]),((1,3),[some 0,some 7,some 2,some 1,none,some 3,some 4,some 5]),((1,6),[some 0,some 1,none,some 6,some 2,some 3,some 4,some 5]),((1,7),[some 0,some 7,none,some 1,some 2,some 3,some 4,some 5]),((3,6),[some 0,some 1,some 2,some 6,none,some 3,some 4,some 5]),((3,7),[some 0,some 1,some 2,some 7,none,some 3,some 4,some 5]),((6,7),[some 0,some 7,none,some 6,some 2,some 3,some 4,some 5])], []⟩⟩,
  ⟨[(0,1),(1,2),(1,4),(2,3),(3,4),(3,5),(3,6),(4,5),(5,6),(1,0),(2,1),(4,1),(3,2),(4,3),(5,3),(6,3),(5,4),(6,5)], ⟨[0, 1, 2, 4, 6], [0, 1, 2, 3, 4, 5, 6], [((0,1),[some 0,none,some 1,some 2,some 3,some 4,some 5]),((0,2),[some 0,none,some 2,some 1,some 4,some 3,some 5]),((0,4),[some 0,none,some 4,some 1,some 2,some 3,some 5]),((0,6),[some 0,none,some 6,some 3,some 2,some 1,some 4,some 5]),((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,4),[some 0,some 1,none,some 4,some 3,some 6,some 5]),((1,6),[some 0,some 1,none,some 6,some 3,some 4,some 5]),((2,4),[some 0,some 1,some 4,none,some 2,some 3,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 3,some 5]),((4,6),[some 0,some 1,some 4,none,some 6,some 3,some 5])], []⟩⟩,
  ⟨[(0,1),(0,6),(1,2),(1,5),(2,3),(2,6),(2,7),(3,4),(4,5),(1,0),(6,0),(2,1),(5,1),(3,2),(6,2),(7,2),(4,3),(5,4)], ⟨[0, 1, 4, 6, 7], [4, 5, 1, 0, 6, 2, 7], [((0,1),[some 0,none,some 1,some 2,some 3,some 4,some 5]),((0,4),[some 0,none,some 4,some 3,some 2,some 1,some 5]),((0,6),[some 0,none,some 6,some 2,some 3,some 4,some 5]),((0,7),[some 0,none,some 7,some 2,some 3,some 4,some 5]),((1,4),[some 0,some 6,some 2,some 1,none,some 4,some 5]),((1,6),[some 0,some 6,none,some 1,some 2,some 3,some 4,some 5]),((1,7),[some 0,some 6,some 2,some 7,none,some 1,some 5]),((4,6),[some 0,some 1,some 2,some 6,none,some 4,some 5]),((4,7),[some 0,some 1,some 2,some 7,none,some 4,some 5]),((6,7),[some 0,some 6,none,some 7,some 2,some 1,some 5])], []⟩⟩,
  ⟨[(0,6),(0,7),(1,2),(1,5),(2,3),(3,4),(3,6),(3,7),(4,5),(6,0),(7,0),(2,1),(5,1),(3,2),(4,3),(6,3),(7,3),(5,4)], ⟨[0, 1, 4, 6, 7], [1, 5, 4, 3, 6, 0, 7], [((0,1),[some 0,none,some 1,some 2,some 3,some 4,some 5]),((0,4),[some 0,none,some 4,some 3,some 2,some 1,some 5]),((0,6),[some 0,none,some 6,some 3,some 2,some 1,some 5]),((0,7),[some 0,none,some 7,some 3,some 2,some 1,some 5]),((1,4),[some 0,some 6,some 3,some 4,none,some 1,some 5]),((1,6),[some 0,some 7,some 3,some 6,none,some 1,some 5]),((1,7),[some 0,some 6,some 3,some 7,none,some 1,some 5]),((4,6),[some 0,some 7,some 3,some 6,none,some 4,some 5]),((4,7),[some 0,some 6,some 3,some 7,none,some 4,some 5]),((6,7),[some 0,some 7,none,some 6,some 3,some 4,some 5])], []⟩⟩,
  ⟨[(0,1),(0,6),(1,2),(2,3),(2,6),(2,7),(3,4),(4,5),(4,7),(1,0),(6,0),(2,1),(3,2),(6,2),(7,2),(4,3),(5,4),(7,4)], ⟨[0, 1, 3, 6, 7], [1, 0, 6, 2, 3, 4, 7], [((0,1),[some 0,none,some 1,some 2,some 3,some 4,some 5]),((0,3),[some 0,none,some 3,some 2,some 7,some 4,some 5]),((0,6),[some 0,none,some 6,some 2,some 3,some 4,some 5]),((0,7),[some 0,none,some 7,some 2,some 3,some 4,some 5]),((1,3),[some 0,some 6,some 2,some 1,none,some 3,some 4,some 5]),((1,6),[some 0,some 6,none,some 1,some 2,some 3,some 4,some 5]),((1,7),[some 0,some 1,none,some 7,some 2,some 3,some 4,some 5]),((3,6),[some 0,some 1,some 2,some 6,none,some 3,some 4,some 5]),((3,7),[some 0,some 1,some 2,some 7,none,some 3,some 4,some 5]),((6,7),[some 0,some 6,none,some 7,some 2,some 3,some 4,some 5])], []⟩⟩,
  ⟨[(0,1),(0,4),(1,2),(2,3),(2,6),(2,7),(3,4),(4,5),(5,6),(1,0),(4,0),(2,1),(3,2),(6,2),(7,2),(4,3),(5,4),(6,5)], ⟨[0, 1, 4, 6, 7], [1, 0, 4, 5, 6, 2, 7], [((0,1),[some 0,none,some 1,some 2,some 3,some 4,some 5]),((0,4),[some 0,none,some 4,some 3,some 2,some 6,some 5]),((0,6),[some 0,none,some 6,some 2,some 3,some 4,some 5]),((0,7),[some 0,none,some 7,some 2,some 3,some 4,some 5]),((1,4),[some 0,some 4,none,some 1,some 2,some 6,some 5]),((1,6),[some 0,some 1,none,some 6,some 2,some 3,some 4,some 5]),((1,7),[some 0,some 1,none,some 7,some 2,some 6,some 5]),((4,6),[some 0,some 1,some 2,some 6,none,some 4,some 5]),((4,7),[some 0,some 1,some 2,some 7,none,some 4,some 5]),((6,7),[some 0,some 1,some 2,some 7,none,some 6,some 5])], []⟩⟩,
  ⟨[(0,1),(0,4),(1,2),(2,3),(3,4),(3,6),(5,6),(5,7),(1,0),(4,0),(2,1),(3,2),(4,3),(6,3),(6,5),(7,5)], ⟨[1, 2, 4, 6, 7], [2, 1, 0, 4, 3, 6, 5, 7], [((1,2),[some 0,some 1,none,some 2,some 3,some 6,some 5]),((1,4),[some 0,some 1,none,some 4,some 3,some 6,some 5]),((1,6),[some 0,some 4,some 3,some 2,some 1,none,some 6,some 5]),((1,7),[some 0,some 4,some 3,some 2,some 1,none,some 7,some 5]),((2,4),[some 0,some 4,none,some 2,some 3,some 6,some 5]),((2,6),[some 0,some 4,some 3,some 2,none,some 6,some 5]),((2,7),[some 0,some 4,some 3,some 2,none,some 7,some 5]),((4,6),[some 0,some 1,some 2,some 3,some 4,none,some 6,some 5]),((4,7),[some 0,some 1,some 2,some 3,some 4,none,some 7,some 5]),((6,7),[some 0,some 4,some 3,some 6,none,some 7,some 5])], []⟩⟩,
  ⟨[(0,1),(1,2),(1,7),(2,3),(3,4),(3,6),(3,7),(4,5),(5,6),(5,7),(1,0),(2,1),(7,1),(3,2),(4,3),(6,3),(7,3),(5,4),(6,5),(7,5)], ⟨[0, 1, 2, 4, 6], [0, 1, 2, 3, 4, 5, 6], [((0,1),[some 0,none,some 1,some 2,some 3,some 4,some 5]),((0,2),[some 0,none,some 2,some 1,some 7,some 3,some 4,some 5]),((0,4),[some 0,none,some 4,some 3,some 2,some 1,some 7,some 5]),((0,6),[some 0,none,some 6,some 3,some 2,some 1,some 7,some 5]),((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,4),[some 0,some 1,none,some 4,some 3,some 6,some 5]),((1,6),[some 0,some 1,none,some 6,some 3,some 4,some 5]),((2,4),[some 0,some 1,some 7,some 3,some 2,none,some 4,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 3,some 4,some 5]),((4,6),[some 0,some 1,some 2,some 3,some 6,none,some 4,some 5])], []⟩⟩,
  ⟨[(0,2),(0,6),(1,2),(1,3),(2,3),(2,5),(3,4),(3,6),(4,5),(2,0),(6,0),(2,1),(3,1),(3,2),(5,2),(4,3),(6,3),(5,4)], ⟨[0, 1, 2, 4, 6], [1, 2, 0, 6, 3, 4], [((0,1),[some 0,none,some 1,some 2,some 3,some 4,some 5]),((0,2),[some 0,none,some 2,some 1,some 3,some 4,some 5]),((0,4),[some 0,none,some 4,some 3,some 1,some 2,some 5]),((0,6),[some 0,none,some 6,some 3,some 1,some 2,some 5]),((1,2),[some 0,some 6,some 3,some 1,none,some 2,some 5]),((1,4),[some 0,some 2,some 3,some 1,none,some 4,some 5]),((1,6),[some 0,some 6,none,some 1,some 3,some 2,some 5]),((2,4),[some 0,some 6,some 3,some 4,none,some 2,some 5]),((2,6),[some 0,some 6,none,some 2,some 3,some 4,some 5]),((4,6),[some 0,some 6,none,some 4,some 3,some 2,some 5])], []⟩⟩,
  ⟨[(0,1),(0,6),(1,2),(2,3),(2,4),(2,5),(3,4),(3,6),(4,5),(1,0),(6,0),(2,1),(3,2),(4,2),(5,2),(4,3),(6,3),(5,4)], ⟨[1, 2, 3, 4, 5], [1, 2, 3, 4, 5], [((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,3),[some 0,some 1,none,some 3,some 2,some 4,some 5]),((1,4),[some 0,some 1,none,some 4,some 3,some 2,some 5]),((1,5),[some 0,some 6,some 3,some 2,some 1,none,some 5]),((2,3),[some 0,some 1,some 2,none,some 3,some 4,some 5]),((2,4),[some 0,some 6,some 3,some 4,none,some 2,some 5]),((2,5),[some 0,some 6,some 3,some 4,some 2,none,some 5]),((3,4),[some 0,some 6,some 3,none,some 4,some 2,some 5]),((3,5),[some 0,some 1,some 2,some 4,some 3,none,some 5]),((4,5),[some 0,some 1,some 2,some 3,some 4,none,some 5])], []⟩⟩,
  ⟨[(0,1),(1,2),(1,4),(1,5),(2,3),(3,4),(3,7),(4,5),(5,7),(1,0),(2,1),(4,1),(5,1),(3,2),(4,3),(7,3),(5,4),(7,5)], ⟨[0, 1, 2, 4, 7], [0, 1, 2, 3, 4, 5, 7], [((0,1),[some 0,none,some 1,some 2,some 3,some 4,some 5]),((0,2),[some 0,none,some 2,some 3,some 4,some 1,some 5]),((0,4),[some 0,none,some 4,some 3,some 2,some 1,some 5]),((0,7),[some 0,none,some 7,some 3,some 2,some 1,some 5]),((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,4),[some 0,some 1,none,some 4,some 3,some 7,some 5]),((1,7),[some 0,some 1,none,some 7,some 3,some 4,some 5]),((2,4),[some 0,some 1,some 4,none,some 2,some 3,some 7,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 3,some 4,some 5]),((4,7),[some 0,some 1,some 2,some 3,some 7,none,some 4,some 5])], []⟩⟩,
  ⟨[(0,1),(0,3),(1,2),(1,6),(1,7),(2,3),(3,4),(3,6),(4,5),(5,7),(1,0),(3,0),(2,1),(6,1),(7,1),(3,2),(4,3),(6,3),(5,4),(7,5)], ⟨[0, 1, 2, 4, 7], [0, 1, 2, 3, 4, 5, 7], [((0,1),[some 0,none,some 1,some 2,some 3,some 4,some 5]),((0,2),[some 0,none,some 2,some 1,some 6,some 3,some 4,some 5]),((0,4),[some 0,none,some 4,some 3,some 2,some 1,some 7,some 5]),((0,7),[some 0,none,some 7,some 1,some 2,some 3,some 4,some 5]),((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,4),[some 0,some 3,some 2,some 1,none,some 4,some 5]),((1,7),[some 0,some 3,some 2,some 1,none,some 7,some 5]),((2,4),[some 0,some 3,some 6,some 1,some 2,none,some 4,some 5]),((2,7),[some 0,some 1,some 7,none,some 2,some 3,some 4,some 5]),((4,7),[some 0,some 3,some 2,some 1,some 7,none,some 4,some 5])], []⟩⟩,
  ⟨[(0,1),(0,3),(1,2),(2,3),(2,4),(2,6),(3,4),(4,5),(5,6),(1,0),(3,0),(2,1),(3,2),(4,2),(6,2),(4,3),(5,4),(6,5)], ⟨[0, 1, 3, 4, 6], [1, 0, 3, 4, 2, 6], [((0,1),[some 0,none,some 1,some 2,some 3,some 4,some 5]),((0,3),[some 0,none,some 3,some 4,some 2,some 6,some 5]),((0,4),[some 0,none,some 4,some 3,some 2,some 6,some 5]),((0,6),[some 0,none,some 6,some 2,some 3,some 4,some 5]),((1,3),[some 0,some 3,none,some 1,some 2,some 4,some 5]),((1,4),[some 0,some 3,some 2,some 1,none,some 4,some 5]),((1,6),[some 0,some 1,none,some 6,some 2,some 4,some 5]),((3,4),[some 0,some 1,some 2,some 3,none,some 4,some 5]),((3,6),[some 0,some 3,none,some 6,some 2,some 4,some 5]),((4,6),[some 0,some 1,some 2,some 6,none,some 4,some 5])], []⟩⟩,
  ⟨[(0,1),(1,2),(1,3),(2,3),(2,6),(3,4),(4,5),(5,6),(1,0),(2,1),(3,1),(3,2),(6,2),(4,3),(5,4),(6,5)], ⟨[0, 1, 2, 3, 4], [0, 1, 2, 3, 4], [((0,1),[some 0,none,some 1,some 2,some 3,some 4,some 5]),((0,2),[some 0,none,some 2,some 1,some 3,some 4,some 5]),((0,3),[some 0,none,some 3,some 1,some 2,some 6,some 5]),((0,4),[some 0,none,some 4,some 3,some 2,some 6,some 5]),((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,3),[some 0,some 1,none,some 3,some 2,some 6,some 5]),((1,4),[some 0,some 1,none,some 4,some 3,some 2,some 6,some 5]),((2,3),[some 0,some 1,some 2,none,some 3,some 4,some 5]),((2,4),[some 0,some 1,some 3,some 2,none,some 4,some 5]),((3,4),[some 0,some 1,some 2,some 3,none,some 4,some 5])], []⟩⟩,
  ⟨[(0,1),(1,2),(1,3),(1,4),(2,3),(3,4),(3,6),(4,5),(5,6),(1,0),(2,1),(3,1),(4,1),(3,2),(4,3),(6,3),(5,4),(6,5)], ⟨[0, 1, 2, 4, 6], [0, 1, 2, 3, 4, 5, 6], [((0,1),[some 0,none,some 1,some 2,some 3,some 4,some 5]),((0,2),[some 0,none,some 2,some 1,some 3,some 4,some 5]),((0,4),[some 0,none,some 4,some 1,some 3,some 6,some 5]),((0,6),[some 0,none,some 6,some 3,some 1,some 4,some 5]),((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,4),[some 0,some 1,none,some 4,some 3,some 6,some 5]),((1,6),[some 0,some 1,none,some 6,some 3,some 4,some 5]),((2,4),[some 0,some 1,some 3,some 2,none,some 4,some 5]),((2,6),[some 0,some 1,some 3,some 2,none,some 6,some 5]),((4,6),[some 0,some 1,some 3,some 6,none,some 4,some 5])], []⟩⟩,
  ⟨[(0,1),(0,6),(1,2),(2,3),(2,6),(2,7),(3,4),(4,5),(1,0),(6,0),(2,1),(3,2),(6,2),(7,2),(4,3),(5,4)], ⟨[0, 1, 6, 7], [1, 0, 6, 2, 7], [((0,1),[some 0,none,some 1,some 2,some 3,some 4,some 5]),((0,6),[some 0,none,some 6,some 2,some 3,some 4,some 5]),((0,7),[some 0,none,some 7,some 2,some 3,some 4,some 5]),((1,6),[some 0,some 6,none,some 1,some 2,some 3,some 4,some 5]),((1,7),[some 0,some 1,none,some 7,some 2,some 3,some 4,some 5]),((6,7),[some 0,some 6,none,some 7,some 2,some 3,some 4,some 5])], [((6,7),[0, 6, 7, 2, 3, 4, 5])]⟩⟩,
  ⟨[(0,1),(1,2),(1,6),(2,3),(3,4),(3,6),(3,7),(4,5),(1,0),(2,1),(6,1),(3,2),(4,3),(6,3),(7,3),(5,4)], ⟨[1, 2, 6, 7], [2, 1, 6, 3, 7], [((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,6),[some 0,some 1,none,some 6,some 3,some 4,some 5]),((1,7),[some 0,some 1,none,some 7,some 3,some 4,some 5]),((2,6),[some 0,some 1,some 6,none,some 2,some 3,some 4,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 3,some 4,some 5]),((6,7),[some 0,some 1,some 6,none,some 7,some 3,some 4,some 5])], [((6,7),[0, 1, 6, 7, 3, 4, 5])]⟩⟩,
  ⟨[(0,1),(1,2),(1,6),(2,3),(3,4),(3,6),(3,7),(4,5),(1,0),(2,1),(6,1),(3,2),(4,3),(6,3),(7,3),(5,4)], ⟨[1, 2, 6, 7], [2, 1, 6, 3, 7], [((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,6),[some 0,some 1,none,some 6,some 3,some 4,some 5]),((1,7),[some 0,some 1,none,some 7,some 3,some 4,some 5]),((2,6),[some 0,some 1,some 6,none,some 2,some 3,some 4,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 3,some 4,some 5]),((6,7),[some 0,some 1,some 6,none,some 7,some 3,some 4,some 5])], [((6,7),[0, 1, 6, 7, 3, 4, 5])]⟩⟩,
  ⟨[(0,1),(1,2),(1,4),(2,3),(2,6),(2,7),(3,4),(4,5),(4,6),(1,0),(2,1),(4,1),(3,2),(6,2),(7,2),(4,3),(5,4),(6,4)], ⟨[0, 1, 3, 6], [0, 1, 2, 3, 4, 6], [((0,1),[some 0,none,some 1,some 2,some 3,some 4,some 5]),((0,3),[some 0,none,some 3,some 2,some 1,some 4,some 5]),((0,6),[some 0,none,some 6,some 2,some 1,some 4,some 5]),((1,3),[some 0,some 1,none,some 3,some 2,some 6,some 4,some 5]),((1,6),[some 0,some 1,none,some 6,some 2,some 3,some 4,some 5]),((3,6),[some 0,some 1,some 2,some 6,none,some 3,some 4,some 5])], [((6,7),[0, 1, 2, 7, 6, 4, 5])]⟩⟩,
  ⟨[(0,1),(1,2),(2,3),(2,6),(2,7),(3,4),(4,5),(4,6),(1,0),(2,1),(3,2),(6,2),(7,2),(4,3),(5,4),(6,4)], ⟨[0, 1, 3, 6], [0, 1, 2, 3, 4, 6], [((0,1),[some 0,none,some 1,some 2,some 3,some 4,some 5]),((0,3),[some 0,none,some 3,some 2,some 6,some 4,some 5]),((0,6),[some 0,none,some 6,some 2,some 3,some 4,some 5]),((1,3),[some 0,some 1,none,some 3,some 2,some 6,some 4,some 5]),((1,6),[some 0,some 1,none,some 6,some 2,some 3,some 4,some 5]),((3,6),[some 0,some 1,some 2,some 6,none,some 3,some 4,some 5])], [((6,7),[0, 1, 2, 7, 6, 4, 5])]⟩⟩,
  ⟨[(0,1),(0,3),(1,2),(2,3),(3,4),(3,5),(3,6),(3,7),(4,5),(5,6),(1,0),(3,0),(2,1),(3,2),(4,3),(5,3),(6,3),(7,3),(5,4),(6,5)], ⟨[1, 2, 4, 6], [1, 2, 3, 4, 5, 6], [((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,4),[some 0,some 3,some 2,some 1,none,some 4,some 5]),((1,6),[some 0,some 3,some 2,some 1,none,some 6,some 5]),((2,4),[some 0,some 1,some 2,none,some 4,some 3,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 3,some 5]),((4,6),[some 0,some 1,some 2,some 3,some 6,none,some 4,some 5])], [((6,7),[0, 1, 2, 3, 7, 6, 5])]⟩⟩
]

def oddGuard (S : Shape 5) : Prop :=
  True

private instance (S : Shape 5) : Decidable (oddGuard S) := by
  unfold oddGuard
  infer_instance

def localBound (S : Shape 5) : Prop :=
  (S.h=0 ∨ S.h=1 ∨ S.h=2) ∧ 2*5+count S.b+count S.c > 5+5+S.off.card ∧
  noCollision S.i S.j S.b=true ∧ noCollision S.i S.j S.c=true ∧ oddGuard S

private instance (S : Shape 5) : Decidable (localBound S) := by
  unfold localBound
  infer_instance

def guard (S : Shape 5) (W : Cover 5) : Prop :=
  W.rows.length=4 → 6≤W.carrier.length ∨ W.carrier.length+W.capQ S+W.capExt S 0+W.capExt S 1≤17
private instance (S : Shape 5) (W : Cover 5) : Decidable (guard S W) := by unfold guard;infer_instance

def left : Shape 5 :=
  ⟨0,{(1,3),(1,4),(1,5)},(ends 0 0).1,(ends 0 0).2,some none,some none⟩
def right : Shape 5 :=
  ⟨0,{(0,2),(2,4),(2,5)},(ends 0 2).1,(ends 0 2).2,some none,some none⟩
def middle : Shape 5 :=
  ⟨1,{(0,2),(2,4),(2,5)},(ends 1 0).1,(ends 1 0).2,some none,some none⟩

def Border (S : Shape 5) : Prop := S=left ∨ S=right ∨ S=middle

private def same_shape (S T : Shape 5) : Prop :=
  S.h=T.h ∧ S.off=T.off ∧ S.i=T.i ∧ S.j=T.j ∧ S.b=T.b ∧ S.c=T.c

private instance (S T : Shape 5) : Decidable (same_shape S T) := by unfold same_shape; infer_instance
private theorem eq_of_same_shape (S T : Shape 5) (same : same_shape S T) : S=T := by
  cases S
  cases T
  obtain ⟨h,off,i,j,b,c⟩ := same
  congr

private def exceptional (S : Shape 5) : Prop := same_shape S left ∨ same_shape S right ∨ same_shape S middle
private instance (S : Shape 5) : Decidable (exceptional S) := by unfold exceptional; infer_instance

private def found (S : Shape 5) : Prop :=
  (∃ R∈directs,fits S R.need) ∨ (∃ R∈payments,R.usable S ∧ guard S R.plan) ∨ exceptional S

private instance (S : Shape 5) : Decidable (found S) := by
  unfold found
  infer_instance

private def options (i j : Core 5) : List (Option (Option (Core 5))) :=
  ([none,some none]++((List.finRange (5+1)).map fun i=>some (some i))).filter (noCollision i j)

private theorem selectable (i j : Core 5) (b : Option (Option (Core 5)))
    (passes : noCollision i j b=true) : b∈options i j := by
  apply List.mem_filter.mpr
  refine ⟨?_,passes⟩
  cases b with
  | none => exact List.mem_append_left _ (List.mem_cons_self)
  | some b =>
    cases b with
    | none => exact List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)
    | some k => exact List.mem_append_right _ (List.mem_map.mpr ⟨k,List.mem_finRange _,rfl⟩)

private def checked (h n : Nat) (pair : Fin 3) : Bool :=
  (Odd35StockSets.enumerate n (available (q:=5) h)).all fun row =>
    let ends := ends (q:=5) h pair
    let opts := options ends.1 ends.2
    opts.all fun b => opts.all fun c =>
      let S : Shape 5 := ⟨h,row.toFinset,ends.1,ends.2,b,c⟩
      decide (localBound S → found S)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem audit (h n : Nat) (allowed : h=0 ∨ h=1 ∨ h=2) (cap : n≤5) (pair : Fin 3) :
    checked h n pair=true := by
  have cases : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 := by omega
  have pairs : pair=0 ∨ pair=1 ∨ pair=2 := by omega
  rcases allowed with rfl|rfl|rfl <;> rcases cases with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases pairs with rfl|rfl|rfl <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem choose (h : Nat) (loss : Finset (Edge 5)) (pair : Fin 3)
    (b c : Option (Option (Core 5)))
    (legal : ∀ e∈loss,e∈available h) (small : loss.card≤5)
    (bound : localBound ⟨h,loss,(ends h pair).1,(ends h pair).2,b,c⟩) :
    let S : Shape 5 := ⟨h,loss,(ends h pair).1,(ends h pair).2,b,c⟩
    (∃ order,cert S order) ∨ (∃ P : Cover 5,Odd31FanData.Valid S P ∧ guard S P) ∨ Border S := by
  obtain ⟨row,listed,eq⟩ := Odd35StockSets.covers loss.card _ loss rfl legal
  have done := List.all_eq_true.mp (audit h loss.card bound.1 small pair) row listed
  have gave := List.all_eq_true.mp (List.all_eq_true.mp done b (selectable _ _ b bound.2.2.1))
    c (selectable _ _ c bound.2.2.2.1)
  have result := of_decide_eq_true gave (by rwa [eq])
  rcases result with ⟨R,listed,fit⟩|⟨R,listed,fit,tight⟩|edge
  · have checked : (directs.all fun d=>decide d.valid)=true := by decide +kernel
    exact .inl ⟨R.route,R.realize _ (of_decide_eq_true (List.all_eq_true.mp checked R listed))
      (by simpa only [eq] using fit)⟩
  · have checked : (payments.all fun d=>decide d.valid)=true := by decide +kernel
    exact .inr (.inl ⟨R.plan,R.realize _ (of_decide_eq_true (List.all_eq_true.mp checked R listed))
      (by simpa only [eq] using fit), by simpa only [eq] using tight⟩)
  · right
    right
    have converted : exceptional ⟨h,loss,(ends h pair).1,(ends h pair).2,b,c⟩ := by simpa only [eq] using edge
    rcases converted with l|r|m
    · exact Or.inl (eq_of_same_shape _ _ l)
    · exact Or.inr (Or.inl (eq_of_same_shape _ _ r))
    exact Or.inr (Or.inr (eq_of_same_shape _ _ m))

#print axioms choose
end Erdos556External.Even20FiveFanCertificate
