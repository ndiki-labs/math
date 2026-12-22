module
import all TeamC8
import all TeamC10
import all TeamC12
import all TeamC14
import all TeamC16
import all TeamC18
import all TeamC20
import all TeamC22
import all TeamC24
import all TeamC26
import all TeamC28
import all Erdos556External.C6Canonical
import all Erdos556External.Even116Ramsey
import all Master74Range
import all Erdos556External.EvenModerateBand
import all Erdos556External.EvenPaidRange82
import all Erdos556External.MasterKnownCases
import all Erdos556External.Odd188Ramsey
import all Erdos556External.Odd223Ramsey
import all Erdos556External.OddAdaptiveBand257
import all Erdos556External.OddFiniteBand225Checks
import all Erdos556External.OddRamsey175Through207
import all Erdos556External.OddRange145
import all Erdos556External.OddRange147
import all Erdos556External.OddRange151
import all Erdos556External.OddRange153
import all Erdos556External.OddRange155
import all Erdos556External.OddRange167
import all Erdos556External.OddRange209
import all Erdos556External.OddShortRampRamsey
import all Odd7779Unified
import all Odd8587Unified
import all Odd8993Unified
import all Odd95107Unified
import all OddRange129
import all OddRange131
import all OddRange135
import all OddRange141
import all TeamC117
import all TeamC119
import all TeamC121
import all TeamC123
import all TeamC30
import all TeamC32
import all TeamC34
import all TeamC36
import all TeamC38
import all TeamC40
import all TeamC13
import all TeamC15
import all TeamC17
import all TeamC19
import all TeamC21
import all TeamC23
import all TeamC25
import all TeamC27
import all TeamC29
import all TeamC31
import all TeamC7
import all TeamC33
import all TeamC35
import all TeamC37
import all TeamC39
import all TeamC41
import all TeamC42
import all TeamC43
import all TeamC44
import all TeamC45
import all TeamC46
import all TeamC47
import all TeamC48
import all TeamC49
import all TeamC5
import all TeamC50
import all TeamC51
import all TeamC52
import all TeamC53
import all TeamC54
import all TeamC55
import all TeamC56
import all TeamC57
import all TeamC58
import all MasterTeamC59
import all TeamC60
import all TeamC61
import all TeamC62
import all TeamC63
import all TeamC64
import all TeamC65
import all TeamC66
import all TeamC67
import all TeamC68
import all TeamC69
import all TeamC70
import all TeamC71
import all TeamC72
import all TeamC73
import all TeamC75
import all TeamOdd109To115
import all TeamOdd125127
import all TeamOdd81To83

namespace Erdos556External.MasterScopeR180
open Erdos556
set_option autoImplicit false
set_option maxHeartbeats 0

theorem master : MasterStatement := by
  intro n minimum
  by_cases tail : 582≤n
  · exact MasterKnownCases.ramsey_known (Or.inr (Or.inr (Or.inr tail)))
  by_cases cycle_31 : n=31
  · subst n
    exact Erdos556External.TeamC31.ramsey
  by_cases four : n=4
  · exact MasterKnownCases.ramsey_known (Or.inl four)
  by_cases nine : n=9
  · exact MasterKnownCases.ramsey_known (Or.inr (Or.inl nine))
  by_cases eleven : n=11
  · exact MasterKnownCases.ramsey_known (Or.inr (Or.inr (Or.inl eleven)))
  by_cases cycle_17 : n=17
  · subst n
    exact Erdos556External.TeamC17.ramsey
  by_cases cycle_19 : n=19
  · subst n
    exact Erdos556External.TeamC19.ramsey
  by_cases cycle_21 : n=21
  · subst n
    exact Erdos556External.TeamC21.ramsey
  by_cases cycle_23 : n=23
  · subst n
    exact Erdos556External.TeamC23.ramsey
  by_cases cycle_25 : n=25
  · subst n
    exact Erdos556External.TeamC25.ramsey
  by_cases cycle_27 : n=27
  · subst n
    exact Erdos556External.TeamC27.ramsey
  by_cases cycle_29 : n=29
  · subst n
    exact Erdos556External.TeamC29.ramsey
  by_cases fifteen_new : n=15
  · subst n
    exact Erdos556External.TeamC15.ramsey
  by_cases thirteen_new : n=13
  · subst n
    exact Erdos556External.TeamC13.ramsey
  by_cases seven_new : n=7
  · subst n
    exact Erdos556External.TeamC7.ramsey
  by_cases eight : n=8
  · subst n
    exact TeamC8.ramsey
  by_cases ten : n=10
  · subst n
    exact TeamC10.ramsey
  by_cases twelve : n=12
  · subst n
    exact TeamC12.ramsey
  by_cases fourteen : n=14
  · subst n
    exact TeamC14.ramsey
  by_cases sixteen : n=16
  · subst n
    exact TeamC16.ramsey
  by_cases eighteen : n=18
  · subst n
    exact TeamC18.ramsey
  by_cases twenty : n=20
  · subst n
    exact TeamC20.ramsey
  by_cases twentyTwo : n=22
  · subst n
    exact TeamC22.ramsey
  by_cases twentyFour : n=24
  · subst n
    exact TeamC24.ramsey
  by_cases twentySix : n=26
  · subst n
    exact TeamC26.ramsey
  by_cases twentyEight : n=28
  · subst n
    exact TeamC28.ramsey
  by_cases even : n%2=0
  · have parity : n%2=0 := even
    by_cases case1 : 232≤n
    · have certified : ∀ n : Nat, 232≤n → n%2=0 → Erdos556.RamseyProperty n (4*n-3) := Erdos556External.Even116Ramsey.from232
      exact certified n case1 parity
    by_cases case4 : 82≤n ∧ n≤92
    · have certified : ∀ n : Nat, 82≤n → n≤92 → n%2=0 → Erdos556.RamseyProperty n (4*n-3) := Erdos556External.EvenPaidRange82.ramsey_extension
      exact certified n case4.1 case4.2 parity
    by_cases case5 : 94≤n ∧ n≤230
    · have certified : ∀ n : Nat, 94 ≤ n → n ≤ 230 → n % 2 = 0 → Erdos556.RamseyProperty n (4*n-3) := Erdos556External.EvenModerateBand.ramsey
      exact certified n case5.1 case5.2 parity
    by_cases case7 : 74≤n ∧ n≤80
    · have certified : ∀ n : Nat, 74≤n → n≤80 → n%2=0 → Erdos556.RamseyProperty n (4*n-3) := Erdos556External.Master74Range.ramsey_extension
      exact certified n case7.1 case7.2 parity
    by_cases case10 : n=6
    · subst n
      exact Erdos556External.C6Canonical.ramsey
    by_cases case23 : n=72
    · subst n
      exact Erdos556External.TeamC72.ramsey
    by_cases case37 : n=70
    · subst n
      exact Erdos556External.TeamC70.ramsey
    by_cases case41 : n=68
    · subst n
      exact Erdos556External.TeamC68.ramsey
    by_cases case42 : n=66
    · subst n
      exact Erdos556External.TeamC66.ramsey
    by_cases case44 : n=64
    · subst n
      exact Erdos556External.TeamC64.ramsey
    by_cases case46 : n=62
    · subst n
      exact Erdos556External.TeamC62.ramsey
    by_cases case47 : n=60
    · subst n
      exact Erdos556External.TeamC60.ramsey
    by_cases case49 : n=58
    · subst n
      exact Erdos556External.TeamC58.ramsey
    by_cases case51 : n=56
    · subst n
      exact Erdos556External.TeamC56.ramsey
    by_cases case53 : n=54
    · subst n
      exact Erdos556External.TeamC54.ramsey
    by_cases case54 : n=52
    · subst n
      exact Erdos556External.TeamC52.ramsey
    by_cases case56 : n=50
    · subst n
      exact Erdos556External.TeamC50.ramsey
    by_cases case59 : n=48
    · subst n
      exact Erdos556External.TeamC48.ramsey
    by_cases case60 : n=46
    · subst n
      exact Erdos556External.TeamC46.ramsey
    by_cases case62 : n=44
    · subst n
      exact Erdos556External.TeamC44.ramsey
    by_cases case63 : n=42
    · subst n
      exact Erdos556External.TeamC42.ramsey
    by_cases case65 : n=40
    · subst n
      exact Erdos556External.TeamC40.ramsey
    by_cases case67 : n=38
    · subst n
      exact Erdos556External.TeamC38.ramsey
    by_cases case69 : n=36
    · subst n
      exact Erdos556External.TeamC36.ramsey
    by_cases case72 : n=34
    · subst n
      exact Erdos556External.TeamC34.ramsey
    by_cases case73 : n=32
    · subst n
      exact Erdos556External.TeamC32.ramsey
    by_cases case74 : n=30
    · subst n
      exact Erdos556External.TeamC30.ramsey
    omega
  have parity : n%2=1 := by omega
  by_cases case2 : 377≤n ∧ n≤581
  · have certified : ∀ n : Nat, 377≤n → n≤581 → n%2=1 → Erdos556.RamseyProperty n (4*n-3) := Erdos556External.Odd188Ramsey.ramsey_extension
    exact certified n case2.1 case2.2 parity
  by_cases case3 : 369≤n ∧ n≤375
  · have certified : ∀ n : Nat, 369≤n → n≤375 → n%2=1 → Erdos556.RamseyProperty n (4*n-3) := Erdos556External.OddShortRampRamsey.ramsey_extension
    exact certified n case3.1 case3.2 parity
  by_cases case6 : 257≤n ∧ n≤367
  · have certified : ∀ n : Nat, 257≤n → n≤367 → n%2=1 → Erdos556.RamseyProperty n (4*n-3) := Erdos556External.OddAdaptiveBand257.ramsey_extension
    exact certified n case6.1 case6.2 parity
  by_cases case8 : 225≤n ∧ n≤255
  · have certified : ∀ n : Nat, 225≤n → n≤255 → n%2=1 → Erdos556.RamseyProperty n (4*n-3) := Erdos556External.OddFiniteBand225Checks.ramsey_extension
    exact certified n case8.1 case8.2 parity
  by_cases case9 : n=223
  · subst n
    exact Erdos556External.Odd223Ramsey.ramsey
  by_cases case11 : 209≤n ∧ n≤221
  · have certified : ∀ n : Nat, 209≤n → n≤221 → n%2=1 → Erdos556.RamseyProperty n (4*n-3) := Erdos556External.OddRange209.ramsey_extension
    exact certified n case11.1 case11.2 parity
  by_cases case12 : 175≤n ∧ n≤207
  · have certified : ∀ n : Nat, 175≤n → n≤207 → n%2=1 → Erdos556.RamseyProperty n (4*n-3) := Erdos556External.OddRamsey175Through207.ramsey_extension
    exact certified n case12.1 case12.2 parity
  by_cases case13 : 155≤n ∧ n≤165
  · have certified : ∀ n : Nat, 155≤n → n≤165 → n%2=1 → Erdos556.RamseyProperty n (4*n-3) := Erdos556External.OddRange155.ramsey_extension
    exact certified n case13.1 case13.2 parity
  by_cases case14 : 167≤n ∧ n≤173
  · have certified : ∀ n : Nat, 167≤n → n≤173 → n%2=1 → Erdos556.RamseyProperty n (4*n-3) := Erdos556External.OddRange167.ramsey_extension
    exact certified n case14.1 case14.2 parity
  by_cases case15 : 153≤n ∧ n≤153
  · have certified : ∀ n : Nat, 153≤n → n≤153 → n%2=1 → Erdos556.RamseyProperty n (4*n-3) := Erdos556External.OddRange153.ramsey_extension
    exact certified n case15.1 case15.2 parity
  by_cases case16 : 151≤n ∧ n≤151
  · have certified : ∀ n : Nat, 151≤n → n≤151 → n%2=1 → Erdos556.RamseyProperty n (4*n-3) := Erdos556External.OddRange151.ramsey_extension
    exact certified n case16.1 case16.2 parity
  by_cases case17 : 147≤n ∧ n≤149
  · have certified : ∀ n : Nat, 147≤n → n≤149 → n%2=1 → Erdos556.RamseyProperty n (4*n-3) := Erdos556External.OddRange147.ramsey_extension
    exact certified n case17.1 case17.2 parity
  by_cases case18 : 145≤n ∧ n≤145
  · have certified : ∀ n : Nat, 145≤n → n≤145 → n%2=1 → Erdos556.RamseyProperty n (4*n-3) := Erdos556External.OddRange145.ramsey_extension
    exact certified n case18.1 case18.2 parity
  by_cases case19 : 141≤n ∧ n≤143
  · have certified : ∀ n : Nat, 141≤n → n≤143 → n%2=1 → Erdos556.RamseyProperty n (4*n-3) := Erdos556External.OddRange141.ramsey_extension
    exact certified n case19.1 case19.2 parity
  by_cases case20 : 135≤n ∧ n≤139
  · have certified : ∀ n : Nat, 135≤n → n≤139 → n%2=1 → Erdos556.RamseyProperty n (4*n-3) := Erdos556External.OddRange135.ramsey_extension
    exact certified n case20.1 case20.2 parity
  by_cases case21 : 131≤n ∧ n≤133
  · have certified : ∀ n : Nat, 131≤n → n≤133 → n%2=1 → Erdos556.RamseyProperty n (4*n-3) := Erdos556External.OddRange131.ramsey_extension
    exact certified n case21.1 case21.2 parity
  by_cases case22 : 129≤n ∧ n≤129
  · have certified : ∀ n : Nat, 129≤n → n≤129 → n%2=1 → Erdos556.RamseyProperty n (4*n-3) := Erdos556External.OddRange129.ramsey_extension
    exact certified n case22.1 case22.2 parity
  by_cases case24 : n=5
  · subst n
    exact Erdos556External.TeamC5.ramsey
  by_cases case25 : n=125
  · subst n
    exact Erdos556External.TeamOdd125127.ramsey125
  by_cases case26 : n=127
  · subst n
    exact Erdos556External.TeamOdd125127.ramsey127
  by_cases case27 : n=123
  · subst n
    exact Erdos556External.TeamC123.ramsey
  by_cases case28 : n=121
  · subst n
    exact Erdos556External.TeamC121.ramsey
  by_cases case29 : n=119
  · subst n
    exact Erdos556External.TeamC119.ramsey
  by_cases case30 : n=117
  · subst n
    exact Erdos556External.TeamC117.ramsey
  by_cases case31 : n=109
  · subst n
    exact Erdos556External.TeamOdd109To115.ramsey109
  by_cases case32 : n=111
  · subst n
    exact Erdos556External.TeamOdd109To115.ramsey111
  by_cases case33 : n=113
  · subst n
    exact Erdos556External.TeamOdd109To115.ramsey113
  by_cases case34 : n=115
  · subst n
    exact Erdos556External.TeamOdd109To115.ramsey115
  by_cases case35 : 95≤n ∧ n≤107
  · have certified : ∀ n : Nat, 95 ≤ n → n ≤ 107 → n % 2 = 1 → Erdos556.RamseyProperty n (4*n-3) := Erdos556External.Odd95107Unified.ramsey
    exact certified n case35.1 case35.2 parity
  by_cases case36 : 89≤n ∧ n≤93
  · have certified : ∀ n : Nat, 89 ≤ n → n ≤ 93 → n % 2 = 1 → Erdos556.RamseyProperty n (4*n-3) := Erdos556External.Odd8993Unified.ramsey
    exact certified n case36.1 case36.2 parity
  by_cases case38 : 85≤n ∧ n≤87
  · have certified : ∀ n : Nat, 85 ≤ n → n ≤ 87 → n % 2 = 1 → Erdos556.RamseyProperty n (4*n-3) := Erdos556External.Odd8587Unified.ramsey
    exact certified n case38.1 case38.2 parity
  by_cases case39 : 81≤n ∧ n≤83
  · have certified : ∀ n : Nat, 81 ≤ n → n ≤ 83 → n % 2 = 1 → Erdos556.RamseyProperty n (4*n-3) := Erdos556External.TeamOdd81To83.ramsey
    exact certified n case39.1 case39.2 parity
  by_cases case40 : 77≤n ∧ n≤79
  · have certified : ∀ n : Nat, 77 ≤ n → n ≤ 79 → n % 2 = 1 → Erdos556.RamseyProperty n (4*n-3) := Erdos556External.Odd7779Unified.ramsey
    exact certified n case40.1 case40.2 parity
  by_cases case43 : n=75
  · subst n
    exact Erdos556External.TeamC75.ramsey
  by_cases case45 : n=73
  · subst n
    exact Erdos556External.TeamC73.ramsey
  by_cases case48 : n=71
  · subst n
    exact Erdos556External.TeamC71.ramsey
  by_cases case50 : n=69
  · subst n
    exact Erdos556External.TeamC69.ramsey
  by_cases case52 : n=67
  · subst n
    exact Erdos556External.TeamC67.ramsey
  by_cases case55 : n=65
  · subst n
    exact Erdos556External.TeamC65.ramsey
  by_cases case57 : n=63
  · subst n
    exact Erdos556External.TeamC63.ramsey
  by_cases case58 : n=61
  · subst n
    exact Erdos556External.TeamC61.ramsey
  by_cases case61 : n=59
  · subst n
    exact Erdos556External.MasterTeamC59.ramsey
  by_cases case64 : n=57
  · subst n
    exact Erdos556External.TeamC57.ramsey
  by_cases case66 : n=55
  · subst n
    exact Erdos556External.TeamC55.ramsey
  by_cases case68 : n=53
  · subst n
    exact Erdos556External.TeamC53.ramsey
  by_cases case70 : n=51
  · subst n
    exact Erdos556External.TeamC51.ramsey
  by_cases case71 : n=49
  · subst n
    exact Erdos556External.TeamC49.ramsey
  by_cases case75 : n=47
  · subst n
    exact Erdos556External.TeamC47.ramsey
  by_cases case76 : n=45
  · subst n
    exact Erdos556External.TeamC45.ramsey
  by_cases case77 : n=43
  · subst n
    exact Erdos556External.TeamC43.ramsey
  by_cases case33new : n=33
  · subst n
    exact Erdos556External.TeamC33.ramsey
  by_cases case35new : n=35
  · subst n
    exact Erdos556External.TeamC35.ramsey
  by_cases case37new : n=37
  · subst n
    exact Erdos556External.TeamC37.ramsey
  by_cases case39new : n=39
  · subst n
    exact Erdos556External.TeamC39.ramsey
  by_cases case78 : n=41
  · subst n
    exact Erdos556External.TeamC41.ramsey
  omega

theorem annexA : ∀ n : Nat, 4 ≤ n → AnnexA n (4*n-3) := by
  intro n hn
  exact (annexA_iff_ramseyProperty (by omega)).mpr (master n hn)

theorem least_order : ∀ n : Nat, 4 ≤ n →
    ∃ r : Nat, IsCycleRamseyNumber n r ∧ r ≤ 4*n-3 :=
  master_iff_ramseyNumberBound.mp master

#print axioms master
#print axioms annexA
#print axioms least_order
end Erdos556External.MasterScopeR180
