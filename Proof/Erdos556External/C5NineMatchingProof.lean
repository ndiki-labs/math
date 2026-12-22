module
import all Erdos556External.C5NineMatchingData
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini, private. Connect balanced reads to the exact graph CNF. -/
namespace Erdos556External.C5NineMatchingProof

open C5NineMatchingCertificate C5NineMatchingData FiniteLookupTree
open KernelRupCertificate StaticRupCertificate
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private def initial : Tree Clause :=
  cycles.pairMap (fun w => clause w false) (fun w => clause w true)

private def clauses : Tree Clause :=
  .fork 1584 initial (steps.map Step.clause)

private def cnf := formula cycles.entries.toArray
private def learned := steps.entries.toArray
private def row := checkRowBy 1584 steps.lookup clauses.lookup

private theorem cyclesValid : cycles.valid=true := by decide +kernel
private theorem stepsValid : steps.valid=true := by decide +kernel
private theorem initialSize : initial.entries.length=1584 := by decide +kernel
private theorem cnfSize : cnf.clauses.size=1584 := by decide +kernel
private theorem learnedSize : learned.size=2175 := by decide +kernel

private theorem clausesValid : clauses.valid=true := by
  have base := Tree.pairMap_valid (fun w => clause w false) (fun w => clause w true)
    cycles cyclesValid
  have recent := Tree.map_valid Step.clause steps stepsValid
  have validInitial : initial.valid=true := base
  simp [clauses,Tree.valid,initialSize,validInitial,recent]

private theorem clausesFlat :
    clauses.entries=(table cnf.clauses learned).toList := by
  simp [clauses,initial,cnf,learned,table,Tree.entries,formula]

private theorem stepExact (i : Nat) : steps.lookup i=learned[i]? := by
  simpa [learned] using Tree.lookup_eq steps stepsValid i

private theorem clauseExact (i : Nat) :
    clauses.lookup i=(table cnf.clauses learned)[i]? := by
  simpa [clausesFlat] using Tree.lookup_eq clauses clausesValid i

private theorem terminal : clauses.lookup 3758 = some [] :=
  by decide +kernel

private theorem block000 : FiniteBooleanRows.slice 2175 32 row 0=true := by decide +kernel
private theorem block001 : FiniteBooleanRows.slice 2175 32 row 1=true := by decide +kernel
private theorem block002 : FiniteBooleanRows.slice 2175 32 row 2=true := by decide +kernel
private theorem block003 : FiniteBooleanRows.slice 2175 32 row 3=true := by decide +kernel
private theorem block004 : FiniteBooleanRows.slice 2175 32 row 4=true := by decide +kernel
private theorem block005 : FiniteBooleanRows.slice 2175 32 row 5=true := by decide +kernel
private theorem block006 : FiniteBooleanRows.slice 2175 32 row 6=true := by decide +kernel
private theorem block007 : FiniteBooleanRows.slice 2175 32 row 7=true := by decide +kernel
private theorem block008 : FiniteBooleanRows.slice 2175 32 row 8=true := by decide +kernel
private theorem block009 : FiniteBooleanRows.slice 2175 32 row 9=true := by decide +kernel
private theorem block010 : FiniteBooleanRows.slice 2175 32 row 10=true := by decide +kernel
private theorem block011 : FiniteBooleanRows.slice 2175 32 row 11=true := by decide +kernel
private theorem block012 : FiniteBooleanRows.slice 2175 32 row 12=true := by decide +kernel
private theorem block013 : FiniteBooleanRows.slice 2175 32 row 13=true := by decide +kernel
private theorem block014 : FiniteBooleanRows.slice 2175 32 row 14=true := by decide +kernel
private theorem block015 : FiniteBooleanRows.slice 2175 32 row 15=true := by decide +kernel
private theorem block016 : FiniteBooleanRows.slice 2175 32 row 16=true := by decide +kernel
private theorem block017 : FiniteBooleanRows.slice 2175 32 row 17=true := by decide +kernel
private theorem block018 : FiniteBooleanRows.slice 2175 32 row 18=true := by decide +kernel
private theorem block019 : FiniteBooleanRows.slice 2175 32 row 19=true := by decide +kernel
private theorem block020 : FiniteBooleanRows.slice 2175 32 row 20=true := by decide +kernel
private theorem block021 : FiniteBooleanRows.slice 2175 32 row 21=true := by decide +kernel
private theorem block022 : FiniteBooleanRows.slice 2175 32 row 22=true := by decide +kernel
private theorem block023 : FiniteBooleanRows.slice 2175 32 row 23=true := by decide +kernel
private theorem block024 : FiniteBooleanRows.slice 2175 32 row 24=true := by decide +kernel
private theorem block025 : FiniteBooleanRows.slice 2175 32 row 25=true := by decide +kernel
private theorem block026 : FiniteBooleanRows.slice 2175 32 row 26=true := by decide +kernel
private theorem block027 : FiniteBooleanRows.slice 2175 32 row 27=true := by decide +kernel
private theorem block028 : FiniteBooleanRows.slice 2175 32 row 28=true := by decide +kernel
private theorem block029 : FiniteBooleanRows.slice 2175 32 row 29=true := by decide +kernel
private theorem block030 : FiniteBooleanRows.slice 2175 32 row 30=true := by decide +kernel
private theorem block031 : FiniteBooleanRows.slice 2175 32 row 31=true := by decide +kernel
private theorem block032 : FiniteBooleanRows.slice 2175 32 row 32=true := by decide +kernel
private theorem block033 : FiniteBooleanRows.slice 2175 32 row 33=true := by decide +kernel
private theorem block034 : FiniteBooleanRows.slice 2175 32 row 34=true := by decide +kernel
private theorem block035 : FiniteBooleanRows.slice 2175 32 row 35=true := by decide +kernel
private theorem block036 : FiniteBooleanRows.slice 2175 32 row 36=true := by decide +kernel
private theorem block037 : FiniteBooleanRows.slice 2175 32 row 37=true := by decide +kernel
private theorem block038 : FiniteBooleanRows.slice 2175 32 row 38=true := by decide +kernel
private theorem block039 : FiniteBooleanRows.slice 2175 32 row 39=true := by decide +kernel
private theorem block040 : FiniteBooleanRows.slice 2175 32 row 40=true := by decide +kernel
private theorem block041 : FiniteBooleanRows.slice 2175 32 row 41=true := by decide +kernel
private theorem block042 : FiniteBooleanRows.slice 2175 32 row 42=true := by decide +kernel
private theorem block043 : FiniteBooleanRows.slice 2175 32 row 43=true := by decide +kernel
private theorem block044 : FiniteBooleanRows.slice 2175 32 row 44=true := by decide +kernel
private theorem block045 : FiniteBooleanRows.slice 2175 32 row 45=true := by decide +kernel
private theorem block046 : FiniteBooleanRows.slice 2175 32 row 46=true := by decide +kernel
private theorem block047 : FiniteBooleanRows.slice 2175 32 row 47=true := by decide +kernel
private theorem block048 : FiniteBooleanRows.slice 2175 32 row 48=true := by decide +kernel
private theorem block049 : FiniteBooleanRows.slice 2175 32 row 49=true := by decide +kernel
private theorem block050 : FiniteBooleanRows.slice 2175 32 row 50=true := by decide +kernel
private theorem block051 : FiniteBooleanRows.slice 2175 32 row 51=true := by decide +kernel
private theorem block052 : FiniteBooleanRows.slice 2175 32 row 52=true := by decide +kernel
private theorem block053 : FiniteBooleanRows.slice 2175 32 row 53=true := by decide +kernel
private theorem block054 : FiniteBooleanRows.slice 2175 32 row 54=true := by decide +kernel
private theorem block055 : FiniteBooleanRows.slice 2175 32 row 55=true := by decide +kernel
private theorem block056 : FiniteBooleanRows.slice 2175 32 row 56=true := by decide +kernel
private theorem block057 : FiniteBooleanRows.slice 2175 32 row 57=true := by decide +kernel
private theorem block058 : FiniteBooleanRows.slice 2175 32 row 58=true := by decide +kernel
private theorem block059 : FiniteBooleanRows.slice 2175 32 row 59=true := by decide +kernel
private theorem block060 : FiniteBooleanRows.slice 2175 32 row 60=true := by decide +kernel
private theorem block061 : FiniteBooleanRows.slice 2175 32 row 61=true := by decide +kernel
private theorem block062 : FiniteBooleanRows.slice 2175 32 row 62=true := by decide +kernel
private theorem block063 : FiniteBooleanRows.slice 2175 32 row 63=true := by decide +kernel
private theorem block064 : FiniteBooleanRows.slice 2175 32 row 64=true := by decide +kernel
private theorem block065 : FiniteBooleanRows.slice 2175 32 row 65=true := by decide +kernel
private theorem block066 : FiniteBooleanRows.slice 2175 32 row 66=true := by decide +kernel
private theorem block067 : FiniteBooleanRows.slice 2175 32 row 67=true := by decide +kernel

private theorem allRows : (List.range 2175).all row = true := by
  apply FiniteBooleanRows.of_slices (width := 32) (by decide)
  intro i bound
  change i<68 at bound
  by_cases left : i<34
  ·
    by_cases left : i<17
    ·
      by_cases left : i<8
      ·
        by_cases left : i<4
        ·
          by_cases left : i<2
          ·
            by_cases left : i<1
            ·
              have atBlock : i=0 := by omega
              simpa only [atBlock] using block000
            ·
              have atBlock : i=1 := by omega
              simpa only [atBlock] using block001
          ·
            by_cases left : i<3
            ·
              have atBlock : i=2 := by omega
              simpa only [atBlock] using block002
            ·
              have atBlock : i=3 := by omega
              simpa only [atBlock] using block003
        ·
          by_cases left : i<6
          ·
            by_cases left : i<5
            ·
              have atBlock : i=4 := by omega
              simpa only [atBlock] using block004
            ·
              have atBlock : i=5 := by omega
              simpa only [atBlock] using block005
          ·
            by_cases left : i<7
            ·
              have atBlock : i=6 := by omega
              simpa only [atBlock] using block006
            ·
              have atBlock : i=7 := by omega
              simpa only [atBlock] using block007
      ·
        by_cases left : i<12
        ·
          by_cases left : i<10
          ·
            by_cases left : i<9
            ·
              have atBlock : i=8 := by omega
              simpa only [atBlock] using block008
            ·
              have atBlock : i=9 := by omega
              simpa only [atBlock] using block009
          ·
            by_cases left : i<11
            ·
              have atBlock : i=10 := by omega
              simpa only [atBlock] using block010
            ·
              have atBlock : i=11 := by omega
              simpa only [atBlock] using block011
        ·
          by_cases left : i<14
          ·
            by_cases left : i<13
            ·
              have atBlock : i=12 := by omega
              simpa only [atBlock] using block012
            ·
              have atBlock : i=13 := by omega
              simpa only [atBlock] using block013
          ·
            by_cases left : i<15
            ·
              have atBlock : i=14 := by omega
              simpa only [atBlock] using block014
            ·
              by_cases left : i<16
              ·
                have atBlock : i=15 := by omega
                simpa only [atBlock] using block015
              ·
                have atBlock : i=16 := by omega
                simpa only [atBlock] using block016
    ·
      by_cases left : i<25
      ·
        by_cases left : i<21
        ·
          by_cases left : i<19
          ·
            by_cases left : i<18
            ·
              have atBlock : i=17 := by omega
              simpa only [atBlock] using block017
            ·
              have atBlock : i=18 := by omega
              simpa only [atBlock] using block018
          ·
            by_cases left : i<20
            ·
              have atBlock : i=19 := by omega
              simpa only [atBlock] using block019
            ·
              have atBlock : i=20 := by omega
              simpa only [atBlock] using block020
        ·
          by_cases left : i<23
          ·
            by_cases left : i<22
            ·
              have atBlock : i=21 := by omega
              simpa only [atBlock] using block021
            ·
              have atBlock : i=22 := by omega
              simpa only [atBlock] using block022
          ·
            by_cases left : i<24
            ·
              have atBlock : i=23 := by omega
              simpa only [atBlock] using block023
            ·
              have atBlock : i=24 := by omega
              simpa only [atBlock] using block024
      ·
        by_cases left : i<29
        ·
          by_cases left : i<27
          ·
            by_cases left : i<26
            ·
              have atBlock : i=25 := by omega
              simpa only [atBlock] using block025
            ·
              have atBlock : i=26 := by omega
              simpa only [atBlock] using block026
          ·
            by_cases left : i<28
            ·
              have atBlock : i=27 := by omega
              simpa only [atBlock] using block027
            ·
              have atBlock : i=28 := by omega
              simpa only [atBlock] using block028
        ·
          by_cases left : i<31
          ·
            by_cases left : i<30
            ·
              have atBlock : i=29 := by omega
              simpa only [atBlock] using block029
            ·
              have atBlock : i=30 := by omega
              simpa only [atBlock] using block030
          ·
            by_cases left : i<32
            ·
              have atBlock : i=31 := by omega
              simpa only [atBlock] using block031
            ·
              by_cases left : i<33
              ·
                have atBlock : i=32 := by omega
                simpa only [atBlock] using block032
              ·
                have atBlock : i=33 := by omega
                simpa only [atBlock] using block033
  ·
    by_cases left : i<51
    ·
      by_cases left : i<42
      ·
        by_cases left : i<38
        ·
          by_cases left : i<36
          ·
            by_cases left : i<35
            ·
              have atBlock : i=34 := by omega
              simpa only [atBlock] using block034
            ·
              have atBlock : i=35 := by omega
              simpa only [atBlock] using block035
          ·
            by_cases left : i<37
            ·
              have atBlock : i=36 := by omega
              simpa only [atBlock] using block036
            ·
              have atBlock : i=37 := by omega
              simpa only [atBlock] using block037
        ·
          by_cases left : i<40
          ·
            by_cases left : i<39
            ·
              have atBlock : i=38 := by omega
              simpa only [atBlock] using block038
            ·
              have atBlock : i=39 := by omega
              simpa only [atBlock] using block039
          ·
            by_cases left : i<41
            ·
              have atBlock : i=40 := by omega
              simpa only [atBlock] using block040
            ·
              have atBlock : i=41 := by omega
              simpa only [atBlock] using block041
      ·
        by_cases left : i<46
        ·
          by_cases left : i<44
          ·
            by_cases left : i<43
            ·
              have atBlock : i=42 := by omega
              simpa only [atBlock] using block042
            ·
              have atBlock : i=43 := by omega
              simpa only [atBlock] using block043
          ·
            by_cases left : i<45
            ·
              have atBlock : i=44 := by omega
              simpa only [atBlock] using block044
            ·
              have atBlock : i=45 := by omega
              simpa only [atBlock] using block045
        ·
          by_cases left : i<48
          ·
            by_cases left : i<47
            ·
              have atBlock : i=46 := by omega
              simpa only [atBlock] using block046
            ·
              have atBlock : i=47 := by omega
              simpa only [atBlock] using block047
          ·
            by_cases left : i<49
            ·
              have atBlock : i=48 := by omega
              simpa only [atBlock] using block048
            ·
              by_cases left : i<50
              ·
                have atBlock : i=49 := by omega
                simpa only [atBlock] using block049
              ·
                have atBlock : i=50 := by omega
                simpa only [atBlock] using block050
    ·
      by_cases left : i<59
      ·
        by_cases left : i<55
        ·
          by_cases left : i<53
          ·
            by_cases left : i<52
            ·
              have atBlock : i=51 := by omega
              simpa only [atBlock] using block051
            ·
              have atBlock : i=52 := by omega
              simpa only [atBlock] using block052
          ·
            by_cases left : i<54
            ·
              have atBlock : i=53 := by omega
              simpa only [atBlock] using block053
            ·
              have atBlock : i=54 := by omega
              simpa only [atBlock] using block054
        ·
          by_cases left : i<57
          ·
            by_cases left : i<56
            ·
              have atBlock : i=55 := by omega
              simpa only [atBlock] using block055
            ·
              have atBlock : i=56 := by omega
              simpa only [atBlock] using block056
          ·
            by_cases left : i<58
            ·
              have atBlock : i=57 := by omega
              simpa only [atBlock] using block057
            ·
              have atBlock : i=58 := by omega
              simpa only [atBlock] using block058
      ·
        by_cases left : i<63
        ·
          by_cases left : i<61
          ·
            by_cases left : i<60
            ·
              have atBlock : i=59 := by omega
              simpa only [atBlock] using block059
            ·
              have atBlock : i=60 := by omega
              simpa only [atBlock] using block060
          ·
            by_cases left : i<62
            ·
              have atBlock : i=61 := by omega
              simpa only [atBlock] using block061
            ·
              have atBlock : i=62 := by omega
              simpa only [atBlock] using block062
        ·
          by_cases left : i<65
          ·
            by_cases left : i<64
            ·
              have atBlock : i=63 := by omega
              simpa only [atBlock] using block063
            ·
              have atBlock : i=64 := by omega
              simpa only [atBlock] using block064
          ·
            by_cases left : i<66
            ·
              have atBlock : i=65 := by omega
              simpa only [atBlock] using block065
            ·
              by_cases left : i<67
              ·
                have atBlock : i=66 := by omega
                simpa only [atBlock] using block066
              ·
                have atBlock : i=67 := by omega
                simpa only [atBlock] using block067

theorem two_colour_bound : TwoColourBound := by
  apply of_unsat cycles.entries.toArray
  apply unsat_of_verified_lookups cnf learned steps.lookup clauses.lookup stepExact clauseExact
  · rw [cnfSize,learnedSize]
    exact allRows
  · rw [cnfSize,learnedSize]
    exact terminal

#print axioms two_colour_bound

end Erdos556External.C5NineMatchingProof
