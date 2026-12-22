module
import all Odd28CreditChecks00
import all Odd28CreditChecks10
import all Odd28CreditChecks20
import all Odd28CreditChecks30
import all Odd28CreditChecks40
import all Odd28CreditChecks50
import all Odd28CreditChecks60
import all Odd28CreditChecks70
import all Odd28CreditChecks74
import all Odd28CreditChecks78
import all Odd28CreditChecks80
import all Odd28CreditChecks84
import all Odd28CreditChecks88
namespace Erdos556External.Odd28Numbers
open FiniteBooleanRows
set_option maxRecDepth 32768
set_option maxHeartbeats 7000000

theorem credits : Odd28LateRows.verifyCredit 28=true := by
  change (List.range 990).all Odd28CreditChecks.creditCell=true
  apply of_slices (width:=11) (by decide)
  intro j hj
  change j<90 at hj
  have alternatives : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 ∨ j=14 ∨ j=15 ∨ j=16 ∨ j=17 ∨ j=18 ∨ j=19 ∨ j=20 ∨ j=21 ∨ j=22 ∨ j=23 ∨ j=24 ∨ j=25 ∨ j=26 ∨ j=27 ∨ j=28 ∨ j=29 ∨ j=30 ∨ j=31 ∨ j=32 ∨ j=33 ∨ j=34 ∨ j=35 ∨ j=36 ∨ j=37 ∨ j=38 ∨ j=39 ∨ j=40 ∨ j=41 ∨ j=42 ∨ j=43 ∨ j=44 ∨ j=45 ∨ j=46 ∨ j=47 ∨ j=48 ∨ j=49 ∨ j=50 ∨ j=51 ∨ j=52 ∨ j=53 ∨ j=54 ∨ j=55 ∨ j=56 ∨ j=57 ∨ j=58 ∨ j=59 ∨ j=60 ∨ j=61 ∨ j=62 ∨ j=63 ∨ j=64 ∨ j=65 ∨ j=66 ∨ j=67 ∨ j=68 ∨ j=69 ∨ j=70 ∨ j=71 ∨ j=72 ∨ j=73 ∨ j=74 ∨ j=75 ∨ j=76 ∨ j=77 ∨ j=78 ∨ j=79 ∨ j=80 ∨ j=81 ∨ j=82 ∨ j=83 ∨ j=84 ∨ j=85 ∨ j=86 ∨ j=87 ∨ j=88 ∨ j=89 := by omega
  rcases alternatives with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Odd28CreditChecks.row00
  · exact Odd28CreditChecks.row01
  · exact Odd28CreditChecks.row02
  · exact Odd28CreditChecks.row03
  · exact Odd28CreditChecks.row04
  · exact Odd28CreditChecks.row05
  · exact Odd28CreditChecks.row06
  · exact Odd28CreditChecks.row07
  · exact Odd28CreditChecks.row08
  · exact Odd28CreditChecks.row09
  · exact Odd28CreditChecks.row10
  · exact Odd28CreditChecks.row11
  · exact Odd28CreditChecks.row12
  · exact Odd28CreditChecks.row13
  · exact Odd28CreditChecks.row14
  · exact Odd28CreditChecks.row15
  · exact Odd28CreditChecks.row16
  · exact Odd28CreditChecks.row17
  · exact Odd28CreditChecks.row18
  · exact Odd28CreditChecks.row19
  · exact Odd28CreditChecks.row20
  · exact Odd28CreditChecks.row21
  · exact Odd28CreditChecks.row22
  · exact Odd28CreditChecks.row23
  · exact Odd28CreditChecks.row24
  · exact Odd28CreditChecks.row25
  · exact Odd28CreditChecks.row26
  · exact Odd28CreditChecks.row27
  · exact Odd28CreditChecks.row28
  · exact Odd28CreditChecks.row29
  · exact Odd28CreditChecks.row30
  · exact Odd28CreditChecks.row31
  · exact Odd28CreditChecks.row32
  · exact Odd28CreditChecks.row33
  · exact Odd28CreditChecks.row34
  · exact Odd28CreditChecks.row35
  · exact Odd28CreditChecks.row36
  · exact Odd28CreditChecks.row37
  · exact Odd28CreditChecks.row38
  · exact Odd28CreditChecks.row39
  · exact Odd28CreditChecks.row40
  · exact Odd28CreditChecks.row41
  · exact Odd28CreditChecks.row42
  · exact Odd28CreditChecks.row43
  · exact Odd28CreditChecks.row44
  · exact Odd28CreditChecks.row45
  · exact Odd28CreditChecks.row46
  · exact Odd28CreditChecks.row47
  · exact Odd28CreditChecks.row48
  · exact Odd28CreditChecks.row49
  · exact Odd28CreditChecks.row50
  · exact Odd28CreditChecks.row51
  · exact Odd28CreditChecks.row52
  · exact Odd28CreditChecks.row53
  · exact Odd28CreditChecks.row54
  · exact Odd28CreditChecks.row55
  · exact Odd28CreditChecks.row56
  · exact Odd28CreditChecks.row57
  · exact Odd28CreditChecks.row58
  · exact Odd28CreditChecks.row59
  · exact Odd28CreditChecks.row60
  · exact Odd28CreditChecks.row61
  · exact Odd28CreditChecks.row62
  · exact Odd28CreditChecks.row63
  · exact Odd28CreditChecks.row64
  · exact Odd28CreditChecks.row65
  · exact Odd28CreditChecks.row66
  · exact Odd28CreditChecks.row67
  · exact Odd28CreditChecks.row68
  · exact Odd28CreditChecks.row69
  · exact Odd28CreditChecks.row70
  · exact Odd28CreditChecks.row71
  · exact Odd28CreditChecks.row72
  · exact Odd28CreditChecks.row73
  · exact Odd28CreditChecks.row74
  · exact Odd28CreditChecks.row75
  · exact Odd28CreditChecks.row76
  · exact Odd28CreditChecks.row77
  · exact Odd28CreditChecks.row78
  · exact Odd28CreditChecks.row79
  · exact Odd28CreditChecks.row80
  · exact Odd28CreditChecks.row81
  · exact Odd28CreditChecks.row82
  · exact Odd28CreditChecks.row83
  · exact Odd28CreditChecks.row84
  · exact Odd28CreditChecks.row85
  · exact Odd28CreditChecks.row86
  · exact Odd28CreditChecks.row87
  · exact Odd28CreditChecks.row88
  · exact Odd28CreditChecks.row89


end Erdos556External.Odd28Numbers
