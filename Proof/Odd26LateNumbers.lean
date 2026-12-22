module
import all Odd26CreditChecks00
import all Odd26CreditChecks08
import all Odd26CreditChecks16
import all Odd26CreditChecks24
import all Odd26CreditChecks32
import all Odd26CreditChecks40
import all Odd26CreditChecks48
import all Odd26CreditChecks56
import all Odd26CreditChecks64
import all Odd26CreditChecks72
import all Odd26CreditChecks80
namespace Erdos556External.Odd26LateNumbers
open FiniteBooleanRows
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem credits : Odd26LateRows.verifyCredit 26=true := by
  change (List.range 1056).all Odd26CreditChecks.cell=true
  apply of_slices (width:=12) (by decide)
  intro j hj
  change j<88 at hj
  have alternatives : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 ∨ j=14 ∨ j=15 ∨ j=16 ∨ j=17 ∨ j=18 ∨ j=19 ∨ j=20 ∨ j=21 ∨ j=22 ∨ j=23 ∨ j=24 ∨ j=25 ∨ j=26 ∨ j=27 ∨ j=28 ∨ j=29 ∨ j=30 ∨ j=31 ∨ j=32 ∨ j=33 ∨ j=34 ∨ j=35 ∨ j=36 ∨ j=37 ∨ j=38 ∨ j=39 ∨ j=40 ∨ j=41 ∨ j=42 ∨ j=43 ∨ j=44 ∨ j=45 ∨ j=46 ∨ j=47 ∨ j=48 ∨ j=49 ∨ j=50 ∨ j=51 ∨ j=52 ∨ j=53 ∨ j=54 ∨ j=55 ∨ j=56 ∨ j=57 ∨ j=58 ∨ j=59 ∨ j=60 ∨ j=61 ∨ j=62 ∨ j=63 ∨ j=64 ∨ j=65 ∨ j=66 ∨ j=67 ∨ j=68 ∨ j=69 ∨ j=70 ∨ j=71 ∨ j=72 ∨ j=73 ∨ j=74 ∨ j=75 ∨ j=76 ∨ j=77 ∨ j=78 ∨ j=79 ∨ j=80 ∨ j=81 ∨ j=82 ∨ j=83 ∨ j=84 ∨ j=85 ∨ j=86 ∨ j=87 := by omega
  rcases alternatives with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Odd26CreditChecks.row00
  · exact Odd26CreditChecks.row01
  · exact Odd26CreditChecks.row02
  · exact Odd26CreditChecks.row03
  · exact Odd26CreditChecks.row04
  · exact Odd26CreditChecks.row05
  · exact Odd26CreditChecks.row06
  · exact Odd26CreditChecks.row07
  · exact Odd26CreditChecks.row08
  · exact Odd26CreditChecks.row09
  · exact Odd26CreditChecks.row10
  · exact Odd26CreditChecks.row11
  · exact Odd26CreditChecks.row12
  · exact Odd26CreditChecks.row13
  · exact Odd26CreditChecks.row14
  · exact Odd26CreditChecks.row15
  · exact Odd26CreditChecks.row16
  · exact Odd26CreditChecks.row17
  · exact Odd26CreditChecks.row18
  · exact Odd26CreditChecks.row19
  · exact Odd26CreditChecks.row20
  · exact Odd26CreditChecks.row21
  · exact Odd26CreditChecks.row22
  · exact Odd26CreditChecks.row23
  · exact Odd26CreditChecks.row24
  · exact Odd26CreditChecks.row25
  · exact Odd26CreditChecks.row26
  · exact Odd26CreditChecks.row27
  · exact Odd26CreditChecks.row28
  · exact Odd26CreditChecks.row29
  · exact Odd26CreditChecks.row30
  · exact Odd26CreditChecks.row31
  · exact Odd26CreditChecks.row32
  · exact Odd26CreditChecks.row33
  · exact Odd26CreditChecks.row34
  · exact Odd26CreditChecks.row35
  · exact Odd26CreditChecks.row36
  · exact Odd26CreditChecks.row37
  · exact Odd26CreditChecks.row38
  · exact Odd26CreditChecks.row39
  · exact Odd26CreditChecks.row40
  · exact Odd26CreditChecks.row41
  · exact Odd26CreditChecks.row42
  · exact Odd26CreditChecks.row43
  · exact Odd26CreditChecks.row44
  · exact Odd26CreditChecks.row45
  · exact Odd26CreditChecks.row46
  · exact Odd26CreditChecks.row47
  · exact Odd26CreditChecks.row48
  · exact Odd26CreditChecks.row49
  · exact Odd26CreditChecks.row50
  · exact Odd26CreditChecks.row51
  · exact Odd26CreditChecks.row52
  · exact Odd26CreditChecks.row53
  · exact Odd26CreditChecks.row54
  · exact Odd26CreditChecks.row55
  · exact Odd26CreditChecks.row56
  · exact Odd26CreditChecks.row57
  · exact Odd26CreditChecks.row58
  · exact Odd26CreditChecks.row59
  · exact Odd26CreditChecks.row60
  · exact Odd26CreditChecks.row61
  · exact Odd26CreditChecks.row62
  · exact Odd26CreditChecks.row63
  · exact Odd26CreditChecks.row64
  · exact Odd26CreditChecks.row65
  · exact Odd26CreditChecks.row66
  · exact Odd26CreditChecks.row67
  · exact Odd26CreditChecks.row68
  · exact Odd26CreditChecks.row69
  · exact Odd26CreditChecks.row70
  · exact Odd26CreditChecks.row71
  · exact Odd26CreditChecks.row72
  · exact Odd26CreditChecks.row73
  · exact Odd26CreditChecks.row74
  · exact Odd26CreditChecks.row75
  · exact Odd26CreditChecks.row76
  · exact Odd26CreditChecks.row77
  · exact Odd26CreditChecks.row78
  · exact Odd26CreditChecks.row79
  · exact Odd26CreditChecks.row80
  · exact Odd26CreditChecks.row81
  · exact Odd26CreditChecks.row82
  · exact Odd26CreditChecks.row83
  · exact Odd26CreditChecks.row84
  · exact Odd26CreditChecks.row85
  · exact Odd26CreditChecks.row86
  · exact Odd26CreditChecks.row87

theorem tail : Odd26LateRows.verifyTail 26=true := by decide +kernel

theorem late_covers {m s t a b : Nat} (lo : 26≤m) (hi : m≤26)
    (later : 4*m+4≤s) (top : s≤8*m+1) (few : t<Odd26LateRows.links s)
    (aLower : Odd26LateRows.orderFloor m s≤a) (bLower : Odd26LateRows.orderFloor m s≤b)
    (mass : a+b=s+t) :
    Odd26LateRows.Paid m s (Odd26Ramp.minimumDegree m s) t a b := by
  have eq : m=26 := by omega
  subst m
  exact Odd26LateRows.covers (by decide) (by decide) credits tail later top few aLower bLower mass
end Erdos556External.Odd26LateNumbers
