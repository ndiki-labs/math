module
import all Odd27CreditChecks00
import all Odd27CreditChecks08
import all Odd27CreditChecks16
import all Odd27CreditChecks24
import all Odd27CreditChecks32
import all Odd27CreditChecks40
import all Odd27CreditChecks48
import all Odd27CreditChecks56
import all Odd27CreditChecks64
import all Odd27CreditChecks72
import all Odd27CreditChecks80
import all Odd27CreditChecks88
namespace Erdos556External.Odd27LateNumbers
open FiniteBooleanRows
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem credits : Odd27LateRows.verifyCredit 27=true := by
  change (List.range 1104).all Odd27CreditChecks.cell=true
  apply of_slices (width:=12) (by decide)
  intro j hj
  change j<92 at hj
  have alternatives : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 ∨ j=14 ∨ j=15 ∨ j=16 ∨ j=17 ∨ j=18 ∨ j=19 ∨ j=20 ∨ j=21 ∨ j=22 ∨ j=23 ∨ j=24 ∨ j=25 ∨ j=26 ∨ j=27 ∨ j=28 ∨ j=29 ∨ j=30 ∨ j=31 ∨ j=32 ∨ j=33 ∨ j=34 ∨ j=35 ∨ j=36 ∨ j=37 ∨ j=38 ∨ j=39 ∨ j=40 ∨ j=41 ∨ j=42 ∨ j=43 ∨ j=44 ∨ j=45 ∨ j=46 ∨ j=47 ∨ j=48 ∨ j=49 ∨ j=50 ∨ j=51 ∨ j=52 ∨ j=53 ∨ j=54 ∨ j=55 ∨ j=56 ∨ j=57 ∨ j=58 ∨ j=59 ∨ j=60 ∨ j=61 ∨ j=62 ∨ j=63 ∨ j=64 ∨ j=65 ∨ j=66 ∨ j=67 ∨ j=68 ∨ j=69 ∨ j=70 ∨ j=71 ∨ j=72 ∨ j=73 ∨ j=74 ∨ j=75 ∨ j=76 ∨ j=77 ∨ j=78 ∨ j=79 ∨ j=80 ∨ j=81 ∨ j=82 ∨ j=83 ∨ j=84 ∨ j=85 ∨ j=86 ∨ j=87 ∨ j=88 ∨ j=89 ∨ j=90 ∨ j=91 := by omega
  rcases alternatives with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Odd27CreditChecks.row00
  · exact Odd27CreditChecks.row01
  · exact Odd27CreditChecks.row02
  · exact Odd27CreditChecks.row03
  · exact Odd27CreditChecks.row04
  · exact Odd27CreditChecks.row05
  · exact Odd27CreditChecks.row06
  · exact Odd27CreditChecks.row07
  · exact Odd27CreditChecks.row08
  · exact Odd27CreditChecks.row09
  · exact Odd27CreditChecks.row10
  · exact Odd27CreditChecks.row11
  · exact Odd27CreditChecks.row12
  · exact Odd27CreditChecks.row13
  · exact Odd27CreditChecks.row14
  · exact Odd27CreditChecks.row15
  · exact Odd27CreditChecks.row16
  · exact Odd27CreditChecks.row17
  · exact Odd27CreditChecks.row18
  · exact Odd27CreditChecks.row19
  · exact Odd27CreditChecks.row20
  · exact Odd27CreditChecks.row21
  · exact Odd27CreditChecks.row22
  · exact Odd27CreditChecks.row23
  · exact Odd27CreditChecks.row24
  · exact Odd27CreditChecks.row25
  · exact Odd27CreditChecks.row26
  · exact Odd27CreditChecks.row27
  · exact Odd27CreditChecks.row28
  · exact Odd27CreditChecks.row29
  · exact Odd27CreditChecks.row30
  · exact Odd27CreditChecks.row31
  · exact Odd27CreditChecks.row32
  · exact Odd27CreditChecks.row33
  · exact Odd27CreditChecks.row34
  · exact Odd27CreditChecks.row35
  · exact Odd27CreditChecks.row36
  · exact Odd27CreditChecks.row37
  · exact Odd27CreditChecks.row38
  · exact Odd27CreditChecks.row39
  · exact Odd27CreditChecks.row40
  · exact Odd27CreditChecks.row41
  · exact Odd27CreditChecks.row42
  · exact Odd27CreditChecks.row43
  · exact Odd27CreditChecks.row44
  · exact Odd27CreditChecks.row45
  · exact Odd27CreditChecks.row46
  · exact Odd27CreditChecks.row47
  · exact Odd27CreditChecks.row48
  · exact Odd27CreditChecks.row49
  · exact Odd27CreditChecks.row50
  · exact Odd27CreditChecks.row51
  · exact Odd27CreditChecks.row52
  · exact Odd27CreditChecks.row53
  · exact Odd27CreditChecks.row54
  · exact Odd27CreditChecks.row55
  · exact Odd27CreditChecks.row56
  · exact Odd27CreditChecks.row57
  · exact Odd27CreditChecks.row58
  · exact Odd27CreditChecks.row59
  · exact Odd27CreditChecks.row60
  · exact Odd27CreditChecks.row61
  · exact Odd27CreditChecks.row62
  · exact Odd27CreditChecks.row63
  · exact Odd27CreditChecks.row64
  · exact Odd27CreditChecks.row65
  · exact Odd27CreditChecks.row66
  · exact Odd27CreditChecks.row67
  · exact Odd27CreditChecks.row68
  · exact Odd27CreditChecks.row69
  · exact Odd27CreditChecks.row70
  · exact Odd27CreditChecks.row71
  · exact Odd27CreditChecks.row72
  · exact Odd27CreditChecks.row73
  · exact Odd27CreditChecks.row74
  · exact Odd27CreditChecks.row75
  · exact Odd27CreditChecks.row76
  · exact Odd27CreditChecks.row77
  · exact Odd27CreditChecks.row78
  · exact Odd27CreditChecks.row79
  · exact Odd27CreditChecks.row80
  · exact Odd27CreditChecks.row81
  · exact Odd27CreditChecks.row82
  · exact Odd27CreditChecks.row83
  · exact Odd27CreditChecks.row84
  · exact Odd27CreditChecks.row85
  · exact Odd27CreditChecks.row86
  · exact Odd27CreditChecks.row87
  · exact Odd27CreditChecks.row88
  · exact Odd27CreditChecks.row89
  · exact Odd27CreditChecks.row90
  · exact Odd27CreditChecks.row91

theorem tail : Odd27LateRows.verifyTail 27=true := by decide +kernel

theorem late_covers {m s t a b : Nat} (lo : 27≤m) (hi : m≤27)
    (later : 4*m+4≤s) (top : s≤8*m+1) (few : t<Odd27LateRows.links s)
    (aLower : Odd27LateRows.orderFloor m s≤a) (bLower : Odd27LateRows.orderFloor m s≤b)
    (mass : a+b=s+t) :
    Odd27LateRows.Paid m s (Odd27Ramp.minimumDegree m s) t a b := by
  have eq : m=27 := by omega
  subst m
  exact Odd27LateRows.covers (by decide) (by decide) credits tail later top few aLower bLower mass
end Erdos556External.Odd27LateNumbers
