module
import all Erdos556.RamseyBridge
import EpistemePortable.BranchKnown
import EpistemePortable.Branch01
import EpistemePortable.Branch02
import EpistemePortable.Branch03
import EpistemePortable.Branch04
import EpistemePortable.Branch05
import EpistemePortable.Branch06
import EpistemePortable.Branch07
import EpistemePortable.Branch08

namespace Erdos556External.MasterScopeR180
open Erdos556
set_option autoImplicit false
set_option maxHeartbeats 0

theorem master : MasterStatement := by
  intro n minimum
  by_cases tail : 582≤n
  · exact EpistemePortable.BranchKnown.tail n tail
  by_cases cycle_31 : n=31
  · subst n
    exact EpistemePortable.Branch02.case115
  by_cases four : n=4
  · exact EpistemePortable.BranchKnown.four n four
  by_cases nine : n=9
  · exact EpistemePortable.BranchKnown.nine n nine
  by_cases eleven : n=11
  · exact EpistemePortable.BranchKnown.eleven n eleven
  by_cases cycle_17 : n=17
  · subst n
    exact EpistemePortable.Branch03.case124
  by_cases cycle_19 : n=19
  · subst n
    exact EpistemePortable.Branch03.case127
  by_cases cycle_21 : n=21
  · subst n
    exact EpistemePortable.Branch01.case130
  by_cases cycle_23 : n=23
  · subst n
    exact EpistemePortable.Branch02.case133
  by_cases cycle_25 : n=25
  · subst n
    exact EpistemePortable.Branch02.case136
  by_cases cycle_27 : n=27
  · subst n
    exact EpistemePortable.Branch02.case139
  by_cases cycle_29 : n=29
  · subst n
    exact EpistemePortable.Branch02.case142
  by_cases fifteen_new : n=15
  · subst n
    exact EpistemePortable.Branch01.case145
  by_cases thirteen_new : n=13
  · subst n
    exact EpistemePortable.Branch02.case148
  by_cases seven_new : n=7
  · subst n
    exact EpistemePortable.Branch07.case151
  by_cases eight : n=8
  · subst n
    exact EpistemePortable.Branch04.case154
  by_cases ten : n=10
  · subst n
    exact EpistemePortable.Branch07.case157
  by_cases twelve : n=12
  · subst n
    exact EpistemePortable.Branch07.case160
  by_cases fourteen : n=14
  · subst n
    exact EpistemePortable.Branch07.case163
  by_cases sixteen : n=16
  · subst n
    exact EpistemePortable.Branch06.case166
  by_cases eighteen : n=18
  · subst n
    exact EpistemePortable.Branch07.case169
  by_cases twenty : n=20
  · subst n
    exact EpistemePortable.Branch06.case172
  by_cases twentyTwo : n=22
  · subst n
    exact EpistemePortable.Branch04.case175
  by_cases twentyFour : n=24
  · subst n
    exact EpistemePortable.Branch04.case178
  by_cases twentySix : n=26
  · subst n
    exact EpistemePortable.Branch06.case181
  by_cases twentyEight : n=28
  · subst n
    exact EpistemePortable.Branch06.case184
  by_cases even : n%2=0
  · have parity : n%2=0 := even
    by_cases case1 : 232≤n
    · have certified : ∀ n : Nat, 232≤n → n%2=0 → Erdos556.RamseyProperty n (4*n-3) := EpistemePortable.Branch08.case188
      exact certified n case1 parity
    by_cases case4 : 82≤n ∧ n≤92
    · have certified : ∀ n : Nat, 82≤n → n≤92 → n%2=0 → Erdos556.RamseyProperty n (4*n-3) := EpistemePortable.Branch08.case191
      exact certified n case4.1 case4.2 parity
    by_cases case5 : 94≤n ∧ n≤230
    · have certified : ∀ n : Nat, 94 ≤ n → n ≤ 230 → n % 2 = 0 → Erdos556.RamseyProperty n (4*n-3) := EpistemePortable.Branch07.case194
      exact certified n case5.1 case5.2 parity
    by_cases case7 : 74≤n ∧ n≤80
    · have certified : ∀ n : Nat, 74≤n → n≤80 → n%2=0 → Erdos556.RamseyProperty n (4*n-3) := EpistemePortable.Branch08.case197
      exact certified n case7.1 case7.2 parity
    by_cases case10 : n=6
    · subst n
      exact EpistemePortable.Branch08.case201
    by_cases case23 : n=72
    · subst n
      exact EpistemePortable.Branch08.case204
    by_cases case37 : n=70
    · subst n
      exact EpistemePortable.Branch08.case207
    by_cases case41 : n=68
    · subst n
      exact EpistemePortable.Branch08.case210
    by_cases case42 : n=66
    · subst n
      exact EpistemePortable.Branch08.case213
    by_cases case44 : n=64
    · subst n
      exact EpistemePortable.Branch08.case216
    by_cases case46 : n=62
    · subst n
      exact EpistemePortable.Branch08.case219
    by_cases case47 : n=60
    · subst n
      exact EpistemePortable.Branch08.case222
    by_cases case49 : n=58
    · subst n
      exact EpistemePortable.Branch07.case225
    by_cases case51 : n=56
    · subst n
      exact EpistemePortable.Branch07.case228
    by_cases case53 : n=54
    · subst n
      exact EpistemePortable.Branch07.case231
    by_cases case54 : n=52
    · subst n
      exact EpistemePortable.Branch07.case234
    by_cases case56 : n=50
    · subst n
      exact EpistemePortable.Branch07.case237
    by_cases case59 : n=48
    · subst n
      exact EpistemePortable.Branch07.case240
    by_cases case60 : n=46
    · subst n
      exact EpistemePortable.Branch07.case243
    by_cases case62 : n=44
    · subst n
      exact EpistemePortable.Branch06.case246
    by_cases case63 : n=42
    · subst n
      exact EpistemePortable.Branch06.case249
    by_cases case65 : n=40
    · subst n
      exact EpistemePortable.Branch06.case252
    by_cases case67 : n=38
    · subst n
      exact EpistemePortable.Branch06.case255
    by_cases case69 : n=36
    · subst n
      exact EpistemePortable.Branch04.case258
    by_cases case72 : n=34
    · subst n
      exact EpistemePortable.Branch06.case261
    by_cases case73 : n=32
    · subst n
      exact EpistemePortable.Branch07.case264
    by_cases case74 : n=30
    · subst n
      exact EpistemePortable.Branch07.case267
    omega
  have parity : n%2=1 := by omega
  by_cases case2 : 377≤n ∧ n≤581
  · have certified : ∀ n : Nat, 377≤n → n≤581 → n%2=1 → Erdos556.RamseyProperty n (4*n-3) := EpistemePortable.Branch07.case271
    exact certified n case2.1 case2.2 parity
  by_cases case3 : 369≤n ∧ n≤375
  · have certified : ∀ n : Nat, 369≤n → n≤375 → n%2=1 → Erdos556.RamseyProperty n (4*n-3) := EpistemePortable.Branch07.case274
    exact certified n case3.1 case3.2 parity
  by_cases case6 : 257≤n ∧ n≤367
  · have certified : ∀ n : Nat, 257≤n → n≤367 → n%2=1 → Erdos556.RamseyProperty n (4*n-3) := EpistemePortable.Branch07.case277
    exact certified n case6.1 case6.2 parity
  by_cases case8 : 225≤n ∧ n≤255
  · have certified : ∀ n : Nat, 225≤n → n≤255 → n%2=1 → Erdos556.RamseyProperty n (4*n-3) := EpistemePortable.Branch07.case280
    exact certified n case8.1 case8.2 parity
  by_cases case9 : n=223
  · subst n
    exact EpistemePortable.Branch07.case284
  by_cases case11 : 209≤n ∧ n≤221
  · have certified : ∀ n : Nat, 209≤n → n≤221 → n%2=1 → Erdos556.RamseyProperty n (4*n-3) := EpistemePortable.Branch07.case286
    exact certified n case11.1 case11.2 parity
  by_cases case12 : 175≤n ∧ n≤207
  · have certified : ∀ n : Nat, 175≤n → n≤207 → n%2=1 → Erdos556.RamseyProperty n (4*n-3) := EpistemePortable.Branch07.case289
    exact certified n case12.1 case12.2 parity
  by_cases case13 : 155≤n ∧ n≤165
  · have certified : ∀ n : Nat, 155≤n → n≤165 → n%2=1 → Erdos556.RamseyProperty n (4*n-3) := EpistemePortable.Branch07.case292
    exact certified n case13.1 case13.2 parity
  by_cases case14 : 167≤n ∧ n≤173
  · have certified : ∀ n : Nat, 167≤n → n≤173 → n%2=1 → Erdos556.RamseyProperty n (4*n-3) := EpistemePortable.Branch07.case295
    exact certified n case14.1 case14.2 parity
  by_cases case15 : 153≤n ∧ n≤153
  · have certified : ∀ n : Nat, 153≤n → n≤153 → n%2=1 → Erdos556.RamseyProperty n (4*n-3) := EpistemePortable.Branch07.case298
    exact certified n case15.1 case15.2 parity
  by_cases case16 : 151≤n ∧ n≤151
  · have certified : ∀ n : Nat, 151≤n → n≤151 → n%2=1 → Erdos556.RamseyProperty n (4*n-3) := EpistemePortable.Branch07.case301
    exact certified n case16.1 case16.2 parity
  by_cases case17 : 147≤n ∧ n≤149
  · have certified : ∀ n : Nat, 147≤n → n≤149 → n%2=1 → Erdos556.RamseyProperty n (4*n-3) := EpistemePortable.Branch07.case304
    exact certified n case17.1 case17.2 parity
  by_cases case18 : 145≤n ∧ n≤145
  · have certified : ∀ n : Nat, 145≤n → n≤145 → n%2=1 → Erdos556.RamseyProperty n (4*n-3) := EpistemePortable.Branch07.case307
    exact certified n case18.1 case18.2 parity
  by_cases case19 : 141≤n ∧ n≤143
  · have certified : ∀ n : Nat, 141≤n → n≤143 → n%2=1 → Erdos556.RamseyProperty n (4*n-3) := EpistemePortable.Branch07.case310
    exact certified n case19.1 case19.2 parity
  by_cases case20 : 135≤n ∧ n≤139
  · have certified : ∀ n : Nat, 135≤n → n≤139 → n%2=1 → Erdos556.RamseyProperty n (4*n-3) := EpistemePortable.Branch07.case313
    exact certified n case20.1 case20.2 parity
  by_cases case21 : 131≤n ∧ n≤133
  · have certified : ∀ n : Nat, 131≤n → n≤133 → n%2=1 → Erdos556.RamseyProperty n (4*n-3) := EpistemePortable.Branch07.case316
    exact certified n case21.1 case21.2 parity
  by_cases case22 : 129≤n ∧ n≤129
  · have certified : ∀ n : Nat, 129≤n → n≤129 → n%2=1 → Erdos556.RamseyProperty n (4*n-3) := EpistemePortable.Branch06.case319
    exact certified n case22.1 case22.2 parity
  by_cases case24 : n=5
  · subst n
    exact EpistemePortable.Branch08.case323
  by_cases case25 : n=125
  · subst n
    exact EpistemePortable.Branch03.case326
  by_cases case26 : n=127
  · subst n
    exact EpistemePortable.Branch03.case329
  by_cases case27 : n=123
  · subst n
    exact EpistemePortable.Branch05.case332
  by_cases case28 : n=121
  · subst n
    exact EpistemePortable.Branch05.case335
  by_cases case29 : n=119
  · subst n
    exact EpistemePortable.Branch06.case338
  by_cases case30 : n=117
  · subst n
    exact EpistemePortable.Branch06.case341
  by_cases case31 : n=109
  · subst n
    exact EpistemePortable.Branch06.case344
  by_cases case32 : n=111
  · subst n
    exact EpistemePortable.Branch06.case347
  by_cases case33 : n=113
  · subst n
    exact EpistemePortable.Branch06.case350
  by_cases case34 : n=115
  · subst n
    exact EpistemePortable.Branch06.case353
  by_cases case35 : 95≤n ∧ n≤107
  · have certified : ∀ n : Nat, 95 ≤ n → n ≤ 107 → n % 2 = 1 → Erdos556.RamseyProperty n (4*n-3) := EpistemePortable.Branch06.case355
    exact certified n case35.1 case35.2 parity
  by_cases case36 : 89≤n ∧ n≤93
  · have certified : ∀ n : Nat, 89 ≤ n → n ≤ 93 → n % 2 = 1 → Erdos556.RamseyProperty n (4*n-3) := EpistemePortable.Branch06.case358
    exact certified n case36.1 case36.2 parity
  by_cases case38 : 85≤n ∧ n≤87
  · have certified : ∀ n : Nat, 85 ≤ n → n ≤ 87 → n % 2 = 1 → Erdos556.RamseyProperty n (4*n-3) := EpistemePortable.Branch06.case361
    exact certified n case38.1 case38.2 parity
  by_cases case39 : 81≤n ∧ n≤83
  · have certified : ∀ n : Nat, 81 ≤ n → n ≤ 83 → n % 2 = 1 → Erdos556.RamseyProperty n (4*n-3) := EpistemePortable.Branch06.case364
    exact certified n case39.1 case39.2 parity
  by_cases case40 : 77≤n ∧ n≤79
  · have certified : ∀ n : Nat, 77 ≤ n → n ≤ 79 → n % 2 = 1 → Erdos556.RamseyProperty n (4*n-3) := EpistemePortable.Branch03.case367
    exact certified n case40.1 case40.2 parity
  by_cases case43 : n=75
  · subst n
    exact EpistemePortable.Branch03.case371
  by_cases case45 : n=73
  · subst n
    exact EpistemePortable.Branch03.case374
  by_cases case48 : n=71
  · subst n
    exact EpistemePortable.Branch03.case377
  by_cases case50 : n=69
  · subst n
    exact EpistemePortable.Branch03.case380
  by_cases case52 : n=67
  · subst n
    exact EpistemePortable.Branch05.case383
  by_cases case55 : n=65
  · subst n
    exact EpistemePortable.Branch03.case386
  by_cases case57 : n=63
  · subst n
    exact EpistemePortable.Branch05.case389
  by_cases case58 : n=61
  · subst n
    exact EpistemePortable.Branch05.case392
  by_cases case61 : n=59
  · subst n
    exact EpistemePortable.Branch05.case395
  by_cases case64 : n=57
  · subst n
    exact EpistemePortable.Branch05.case398
  by_cases case66 : n=55
  · subst n
    exact EpistemePortable.Branch05.case401
  by_cases case68 : n=53
  · subst n
    exact EpistemePortable.Branch05.case404
  by_cases case70 : n=51
  · subst n
    exact EpistemePortable.Branch05.case407
  by_cases case71 : n=49
  · subst n
    exact EpistemePortable.Branch05.case410
  by_cases case75 : n=47
  · subst n
    exact EpistemePortable.Branch05.case413
  by_cases case76 : n=45
  · subst n
    exact EpistemePortable.Branch05.case416
  by_cases case77 : n=43
  · subst n
    exact EpistemePortable.Branch05.case419
  by_cases case33new : n=33
  · subst n
    exact EpistemePortable.Branch01.case422
  by_cases case35new : n=35
  · subst n
    exact EpistemePortable.Branch05.case425
  by_cases case37new : n=37
  · subst n
    exact EpistemePortable.Branch05.case428
  by_cases case39new : n=39
  · subst n
    exact EpistemePortable.Branch05.case431
  by_cases case78 : n=41
  · subst n
    exact EpistemePortable.Branch05.case434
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
