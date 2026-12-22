module
import all TeamC30PathCells60
import all TeamC30PathCells68
import all TeamC30PathCells76
import all TeamC30PathCells84
import all TeamC30PathCells92
import all TeamC30PathCells100
import all TeamC30PathCells108
import all TeamC30PathCells116

namespace Erdos556External.TeamC30PathCells

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 3000

def stock (s : Nat) : Nat := #[22, 22, 22, 22, 22, 22, 23, 23, 23, 24, 24, 23, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 25, 25, 25, 25, 25, 26, 26, 26, 26, 27, 27, 27, 27, 28, 28, 28, 28, 29, 29, 29, 29, 30, 30, 30, 30, 31, 31][s-60]?.getD 0

def links (s : Nat) : Nat := #[15, 15, 15, 16, 16, 16, 15, 16, 16, 15, 15, 17, 16, 16, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18][s-60]?.getD 0

def plan (s : Nat) (lower : 60 ≤ s) (upper : s < 118) :
    TeamC30CyclicNumbers.OrderPlan s (stock s) (links s) := by
  by_cases at60 : s=60
  · subst s
    exact row60
  by_cases at61 : s=61
  · subst s
    exact row61
  by_cases at62 : s=62
  · subst s
    exact row62
  by_cases at63 : s=63
  · subst s
    exact row63
  by_cases at64 : s=64
  · subst s
    exact row64
  by_cases at65 : s=65
  · subst s
    exact row65
  by_cases at66 : s=66
  · subst s
    exact row66
  by_cases at67 : s=67
  · subst s
    exact row67
  by_cases at68 : s=68
  · subst s
    exact row68
  by_cases at69 : s=69
  · subst s
    exact row69
  by_cases at70 : s=70
  · subst s
    exact row70
  by_cases at71 : s=71
  · subst s
    exact row71
  by_cases at72 : s=72
  · subst s
    exact row72
  by_cases at73 : s=73
  · subst s
    exact row73
  by_cases at74 : s=74
  · subst s
    exact row74
  by_cases at75 : s=75
  · subst s
    exact row75
  by_cases at76 : s=76
  · subst s
    exact row76
  by_cases at77 : s=77
  · subst s
    exact row77
  by_cases at78 : s=78
  · subst s
    exact row78
  by_cases at79 : s=79
  · subst s
    exact row79
  by_cases at80 : s=80
  · subst s
    exact row80
  by_cases at81 : s=81
  · subst s
    exact row81
  by_cases at82 : s=82
  · subst s
    exact row82
  by_cases at83 : s=83
  · subst s
    exact row83
  by_cases at84 : s=84
  · subst s
    exact row84
  by_cases at85 : s=85
  · subst s
    exact row85
  by_cases at86 : s=86
  · subst s
    exact row86
  by_cases at87 : s=87
  · subst s
    exact row87
  by_cases at88 : s=88
  · subst s
    exact row88
  by_cases at89 : s=89
  · subst s
    exact row89
  by_cases at90 : s=90
  · subst s
    exact row90
  by_cases at91 : s=91
  · subst s
    exact row91
  by_cases at92 : s=92
  · subst s
    exact row92
  by_cases at93 : s=93
  · subst s
    exact row93
  by_cases at94 : s=94
  · subst s
    exact row94
  by_cases at95 : s=95
  · subst s
    exact row95
  by_cases at96 : s=96
  · subst s
    exact row96
  by_cases at97 : s=97
  · subst s
    exact row97
  by_cases at98 : s=98
  · subst s
    exact row98
  by_cases at99 : s=99
  · subst s
    exact row99
  by_cases at100 : s=100
  · subst s
    exact row100
  by_cases at101 : s=101
  · subst s
    exact row101
  by_cases at102 : s=102
  · subst s
    exact row102
  by_cases at103 : s=103
  · subst s
    exact row103
  by_cases at104 : s=104
  · subst s
    exact row104
  by_cases at105 : s=105
  · subst s
    exact row105
  by_cases at106 : s=106
  · subst s
    exact row106
  by_cases at107 : s=107
  · subst s
    exact row107
  by_cases at108 : s=108
  · subst s
    exact row108
  by_cases at109 : s=109
  · subst s
    exact row109
  by_cases at110 : s=110
  · subst s
    exact row110
  by_cases at111 : s=111
  · subst s
    exact row111
  by_cases at112 : s=112
  · subst s
    exact row112
  by_cases at113 : s=113
  · subst s
    exact row113
  by_cases at114 : s=114
  · subst s
    exact row114
  by_cases at115 : s=115
  · subst s
    exact row115
  by_cases at116 : s=116
  · subst s
    exact row116
  have last : s=117 := by omega
  subst s
  exact row117

#print axioms plan
end Erdos556External.TeamC30PathCells
