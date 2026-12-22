module
import all Erdos556External.Even47Ramsey
import all Erdos556.RamseyBridge
import all Erdos556External.Even47ProfileData47
import all Erdos556External.Even47ProfileData48
import all Erdos556External.Even47ProfileData49
import all Erdos556External.Even47ProfileData50
import all Erdos556External.Even47ProfileData51
import all Erdos556External.Even47ProfileData52
import all Erdos556External.Even47ProfileData53
import all Erdos556External.Even47ProfileData54
import all Erdos556External.Even47ProfileData55
import all Erdos556External.Even47ProfileData56
import all Erdos556External.Even47ProfileData57
import all Erdos556External.Even47ProfileData58
import all Erdos556External.Even47ProfileData59
import all Erdos556External.Even47ProfileData60
import all Erdos556External.Even47ProfileData61
import all Erdos556External.Even47ProfileData62
import all Erdos556External.Even47ProfileData63
import all Erdos556External.Even47ProfileData64
import all Erdos556External.Even47ProfileData65
import all Erdos556External.Even47ProfileData66
import all Erdos556External.Even47ProfileData67
import all Erdos556External.Even47ProfileData68
import all Erdos556External.Even47ProfileData69
import all Erdos556External.Even47ProfileData70
import all Erdos556External.Even47ProfileData71
import all Erdos556External.Even47ProfileData72
import all Erdos556External.Even47ProfileData73
import all Erdos556External.Even47ProfileData74
import all Erdos556External.Even47ProfileData75
import all Erdos556External.Even47ProfileData76
import all Erdos556External.Even47ProfileData77
import all Erdos556External.Even47ProfileData78
import all Erdos556External.Even47ProfileData79
import all Erdos556External.Even47ProfileData80
import all Erdos556External.Even47ProfileData81
import all Erdos556External.Even47ProfileData82
import all Erdos556External.Even47ProfileData83
import all Erdos556External.Even47ProfileData84
import all Erdos556External.Even47ProfileData85
import all Erdos556External.Even47ProfileData86
import all Erdos556External.Even47ProfileData87
import all Erdos556External.Even47ProfileData88
import all Erdos556External.Even47ProfileData89
import all Erdos556External.Even47ProfileData90
import all Erdos556External.Even47ProfileData91
import all Erdos556External.Even47ProfileData92
import all Erdos556External.Even47ProfileData93
import all Erdos556External.Even47ProfileData94
import all Erdos556External.Even47ProfileData95
import all Erdos556External.Even47ProfileData96
import all Erdos556External.Even47ProfileData97
import all Erdos556External.Even47ProfileData98
import all Erdos556External.Even47ProfileData99
import all Erdos556External.Even47ProfileData100
import all Erdos556External.Even47ProfileData101
import all Erdos556External.Even47ProfileData102
import all Erdos556External.Even47ProfileData103
import all Erdos556External.Even47ProfileData104
import all Erdos556External.Even47ProfileData105
import all Erdos556External.Even47ProfileData106
import all Erdos556External.Even47ProfileData107
import all Erdos556External.Even47ProfileData108
import all Erdos556External.Even47ProfileData109
import all Erdos556External.Even47ProfileData110
import all Erdos556External.Even47ProfileData111
import all Erdos556External.Even47ProfileData112
import all Erdos556External.Even47ProfileData113
import all Erdos556External.Even47ProfileData114
import all Erdos556External.Even47ProfileData115

/-! Christian Hissibini. Exact even window from 94 through 230. -/
namespace Erdos556External.EvenModerateBand

open Erdos556 Erdos556External.Even47Numerics
set_option autoImplicit false
set_option maxRecDepth 4096

private theorem profiles (k : Nat) (lower : 47≤k) (upper : k≤115) : Nonempty (Profile k) := by
  have covered : k=47 ∨ k=48 ∨ k=49 ∨ k=50 ∨ k=51 ∨ k=52 ∨ k=53 ∨ k=54 ∨
    k=55 ∨ k=56 ∨ k=57 ∨ k=58 ∨ k=59 ∨ k=60 ∨ k=61 ∨ k=62 ∨
    k=63 ∨ k=64 ∨ k=65 ∨ k=66 ∨ k=67 ∨ k=68 ∨ k=69 ∨ k=70 ∨
    k=71 ∨ k=72 ∨ k=73 ∨ k=74 ∨ k=75 ∨ k=76 ∨ k=77 ∨ k=78 ∨
    k=79 ∨ k=80 ∨ k=81 ∨ k=82 ∨ k=83 ∨ k=84 ∨ k=85 ∨ k=86 ∨
    k=87 ∨ k=88 ∨ k=89 ∨ k=90 ∨ k=91 ∨ k=92 ∨ k=93 ∨ k=94 ∨
    k=95 ∨ k=96 ∨ k=97 ∨ k=98 ∨ k=99 ∨ k=100 ∨ k=101 ∨ k=102 ∨
    k=103 ∨ k=104 ∨ k=105 ∨ k=106 ∨ k=107 ∨ k=108 ∨ k=109 ∨ k=110 ∨
    k=111 ∨ k=112 ∨ k=113 ∨ k=114 ∨ k=115 := by omega
  rcases covered with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Erdos556External.Even47ProfileData47.profile
  · exact Erdos556External.Even47ProfileData48.profile
  · exact Erdos556External.Even47ProfileData49.profile
  · exact Erdos556External.Even47ProfileData50.profile
  · exact Erdos556External.Even47ProfileData51.profile
  · exact Erdos556External.Even47ProfileData52.profile
  · exact Erdos556External.Even47ProfileData53.profile
  · exact Erdos556External.Even47ProfileData54.profile
  · exact Erdos556External.Even47ProfileData55.profile
  · exact Erdos556External.Even47ProfileData56.profile
  · exact Erdos556External.Even47ProfileData57.profile
  · exact Erdos556External.Even47ProfileData58.profile
  · exact Erdos556External.Even47ProfileData59.profile
  · exact Erdos556External.Even47ProfileData60.profile
  · exact Erdos556External.Even47ProfileData61.profile
  · exact Erdos556External.Even47ProfileData62.profile
  · exact Erdos556External.Even47ProfileData63.profile
  · exact Erdos556External.Even47ProfileData64.profile
  · exact Erdos556External.Even47ProfileData65.profile
  · exact Erdos556External.Even47ProfileData66.profile
  · exact Erdos556External.Even47ProfileData67.profile
  · exact Erdos556External.Even47ProfileData68.profile
  · exact Erdos556External.Even47ProfileData69.profile
  · exact Erdos556External.Even47ProfileData70.profile
  · exact Erdos556External.Even47ProfileData71.profile
  · exact Erdos556External.Even47ProfileData72.profile
  · exact Erdos556External.Even47ProfileData73.profile
  · exact Erdos556External.Even47ProfileData74.profile
  · exact Erdos556External.Even47ProfileData75.profile
  · exact Erdos556External.Even47ProfileData76.profile
  · exact Erdos556External.Even47ProfileData77.profile
  · exact Erdos556External.Even47ProfileData78.profile
  · exact Erdos556External.Even47ProfileData79.profile
  · exact Erdos556External.Even47ProfileData80.profile
  · exact Erdos556External.Even47ProfileData81.profile
  · exact Erdos556External.Even47ProfileData82.profile
  · exact Erdos556External.Even47ProfileData83.profile
  · exact Erdos556External.Even47ProfileData84.profile
  · exact Erdos556External.Even47ProfileData85.profile
  · exact Erdos556External.Even47ProfileData86.profile
  · exact Erdos556External.Even47ProfileData87.profile
  · exact Erdos556External.Even47ProfileData88.profile
  · exact Erdos556External.Even47ProfileData89.profile
  · exact Erdos556External.Even47ProfileData90.profile
  · exact Erdos556External.Even47ProfileData91.profile
  · exact Erdos556External.Even47ProfileData92.profile
  · exact Erdos556External.Even47ProfileData93.profile
  · exact Erdos556External.Even47ProfileData94.profile
  · exact Erdos556External.Even47ProfileData95.profile
  · exact Erdos556External.Even47ProfileData96.profile
  · exact Erdos556External.Even47ProfileData97.profile
  · exact Erdos556External.Even47ProfileData98.profile
  · exact Erdos556External.Even47ProfileData99.profile
  · exact Erdos556External.Even47ProfileData100.profile
  · exact Erdos556External.Even47ProfileData101.profile
  · exact Erdos556External.Even47ProfileData102.profile
  · exact Erdos556External.Even47ProfileData103.profile
  · exact Erdos556External.Even47ProfileData104.profile
  · exact Erdos556External.Even47ProfileData105.profile
  · exact Erdos556External.Even47ProfileData106.profile
  · exact Erdos556External.Even47ProfileData107.profile
  · exact Erdos556External.Even47ProfileData108.profile
  · exact Erdos556External.Even47ProfileData109.profile
  · exact Erdos556External.Even47ProfileData110.profile
  · exact Erdos556External.Even47ProfileData111.profile
  · exact Erdos556External.Even47ProfileData112.profile
  · exact Erdos556External.Even47ProfileData113.profile
  · exact Erdos556External.Even47ProfileData114.profile
  · exact Erdos556External.Even47ProfileData115.profile

theorem annexA (n : Nat) (lower : 94≤n) (upper : n≤230) (even : n%2=0) :
    AnnexA n (4*n-3) :=
  Even47Ramsey.annexA_from_profile n lower upper even (profiles (n/2) (by omega) (by omega))

theorem ramsey (n : Nat) (lower : 94≤n) (upper : n≤230) (even : n%2=0) :
    RamseyProperty n (4*n-3) :=
  (annexA_iff_ramseyProperty (by omega : 2≤n)).mp (annexA n lower upper even)

theorem least_order (n : Nat) (lower : 94≤n) (upper : n≤230) (even : n%2=0) :
    ∃ r : Nat,IsCycleRamseyNumber n r ∧ r≤4*n-3 :=
  leastCycleRamseyOrder (ramsey n lower upper even)

#print axioms ramsey
#print axioms annexA
#print axioms least_order

end Erdos556External.EvenModerateBand
