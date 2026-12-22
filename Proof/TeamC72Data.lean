module
import all TeamC72Rows
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini. Private adaptive profile for the half-length 36. -/
namespace Erdos556External.TeamC72Data

open Erdos556External.Even47Numerics (order pairs)
open Erdos556External.TeamC72Rows
open Erdos556External.EvenAdaptiveDetourNumbers (detour)
open Erdos556External.EvenDepartureSpan (Enough)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

private def values (s : Nat) : Nat :=
  if s<143 then
    if s<71 then
      if s<35 then
        if s<17 then
          if s<8 then
            if s<4 then
              if s<2 then
                0
              else
                1+2*(s-2)
            else
              if s<6 then
                6+4*(s-4)
              else
                15+6*(s-6)
          else
            if s<12 then
              if s<10 then
                28+8*(s-8)
              else
                45+10*(s-10)
            else
              if s<14 then
                66+12*(s-12)
              else
                if s<15 then
                  91
                else
                  105+15*(s-15)
        else
          if s<26 then
            if s<21 then
              if s<19 then
                136+17*(s-17)
              else
                171+19*(s-19)
            else
              if s<23 then
                210+21*(s-21)
              else
                if s<24 then
                  253
                else
                  276+24*(s-24)
          else
            if s<30 then
              if s<28 then
                325+26*(s-26)
              else
                378+28*(s-28)
            else
              if s<32 then
                435+30*(s-30)
              else
                if s<33 then
                  496
                else
                  528+33*(s-33)
      else
        if s<53 then
          if s<44 then
            if s<39 then
              if s<37 then
                595+35*(s-35)
              else
                666+37*(s-37)
            else
              if s<41 then
                741+39*(s-39)
              else
                if s<42 then
                  820
                else
                  861+42*(s-42)
          else
            if s<48 then
              if s<46 then
                946+44*(s-44)
              else
                1035+46*(s-46)
            else
              if s<50 then
                1128+48*(s-48)
              else
                if s<51 then
                  1225
                else
                  1275+51*(s-51)
        else
          if s<62 then
            if s<57 then
              if s<55 then
                1378+53*(s-53)
              else
                1485+55*(s-55)
            else
              if s<59 then
                1596+57*(s-57)
              else
                if s<60 then
                  1711
                else
                  1770+60*(s-60)
          else
            if s<66 then
              if s<64 then
                1891+62*(s-62)
              else
                2016+64*(s-64)
            else
              if s<68 then
                2145+66*(s-66)
              else
                if s<69 then
                  2278
                else
                  2346+69*(s-69)
    else
      if s<107 then
        if s<89 then
          if s<80 then
            if s<75 then
              if s<73 then
                2485+1*(s-71)
              else
                2488+3*(s-73)
            else
              if s<77 then
                2495+5*(s-75)
              else
                if s<78 then
                  2506
                else
                  2513+8*(s-78)
          else
            if s<84 then
              if s<82 then
                2530+10*(s-80)
              else
                2551+12*(s-82)
            else
              if s<86 then
                2576+14*(s-84)
              else
                if s<87 then
                  2605
                else
                  2621+17*(s-87)
        else
          if s<98 then
            if s<93 then
              if s<91 then
                2656+19*(s-89)
              else
                2695+21*(s-91)
            else
              if s<95 then
                2738+23*(s-93)
              else
                if s<96 then
                  2785
                else
                  2810+26*(s-96)
          else
            if s<102 then
              if s<100 then
                2863+28*(s-98)
              else
                2920+30*(s-100)
            else
              if s<104 then
                2981+32*(s-102)
              else
                if s<105 then
                  3046
                else
                  3080+35*(s-105)
      else
        if s<125 then
          if s<116 then
            if s<111 then
              if s<109 then
                3151+37*(s-107)
              else
                3226+39*(s-109)
            else
              if s<113 then
                3305+41*(s-111)
              else
                if s<114 then
                  3388
                else
                  3431+44*(s-114)
          else
            if s<120 then
              if s<118 then
                3520+46*(s-116)
              else
                3613+48*(s-118)
            else
              if s<122 then
                3710+50*(s-120)
              else
                if s<123 then
                  3811
                else
                  3863+53*(s-123)
        else
          if s<134 then
            if s<129 then
              if s<127 then
                3970+55*(s-125)
              else
                4081+57*(s-127)
            else
              if s<131 then
                4196+59*(s-129)
              else
                if s<132 then
                  4315
                else
                  4376+62*(s-132)
          else
            if s<138 then
              if s<136 then
                4501+64*(s-134)
              else
                4630+66*(s-136)
            else
              if s<140 then
                4763+68*(s-138)
              else
                if s<141 then
                  4900
                else
                  4970+71*(s-141)
  else
    if s<214 then
      if s<178 then
        if s<160 then
          if s<151 then
            if s<147 then
              if s<145 then
                5109+11*(s-143)
              else
                5164+44*(s-145)
            else
              5252+44*(s-147)
          else
            if s<155 then
              5428+44*(s-151)
            else
              if s<157 then
                5604+44*(s-155)
              else
                5693+45*(s-157)
        else
          if s<169 then
            if s<164 then
              5828+46*(s-160)
            else
              6012+47*(s-164)
          else
            if s<173 then
              6248+48*(s-169)
            else
              if s<175 then
                6441+49*(s-173)
              else
                if s<176 then
                  6539
                else
                  6588+50*(s-176)
      else
        if s<196 then
          if s<187 then
            if s<182 then
              if s<180 then
                6688+50*(s-178)
              else
                6788+51*(s-180)
            else
              if s<184 then
                6890+51*(s-182)
              else
                if s<185 then
                  6992
                else
                  7044+53*(s-185)
          else
            if s<191 then
              7150+54*(s-187)
            else
              if s<193 then
                7367+55*(s-191)
              else
                7477+56*(s-193)
        else
          if s<205 then
            if s<200 then
              7645+56*(s-196)
            else
              7868+56*(s-200)
          else
            if s<209 then
              8149+57*(s-205)
            else
              if s<211 then
                8378+58*(s-209)
              else
                if s<212 then
                  8494
                else
                  8552+59*(s-212)
    else
      if s<250 then
        if s<232 then
          if s<223 then
            if s<218 then
              if s<216 then
                8670+59*(s-214)
              else
                8788+60*(s-216)
            else
              if s<220 then
                8908+60*(s-218)
              else
                9028+61*(s-220)
          else
            if s<227 then
              if s<225 then
                9211+61*(s-223)
              else
                9334+62*(s-225)
            else
              if s<229 then
                9458+62*(s-227)
              else
                9583+63*(s-229)
        else
          if s<241 then
            if s<236 then
              9772+64*(s-232)
            else
              10028+65*(s-236)
          else
            if s<245 then
              10354+66*(s-241)
            else
              if s<247 then
                10619+67*(s-245)
              else
                if s<248 then
                  10753
                else
                  10820+68*(s-248)
      else
        if s<268 then
          if s<259 then
            if s<254 then
              if s<252 then
                10956+68*(s-250)
              else
                11092+69*(s-252)
            else
              if s<256 then
                11230+69*(s-254)
              else
                11368+70*(s-256)
          else
            if s<263 then
              if s<261 then
                11578+70*(s-259)
              else
                11719+71*(s-261)
            else
              if s<265 then
                11861+71*(s-263)
              else
                12004+72*(s-265)
        else
          if s<277 then
            if s<272 then
              12220+73*(s-268)
            else
              12512+74*(s-272)
          else
            if s<281 then
              12883+75*(s-277)
            else
              if s<283 then
                13184+76*(s-281)
              else
                if s<284 then
                  13336
                else
                  13412+77*(s-284)

private def degrees (s : Nat) : Nat :=
  if s<143 then
    0
  else
    if s<214 then
      if s<178 then
        if s<160 then
          if s<151 then
            if s<147 then
              if s<145 then
                45-45*(s-143)
              else
                45
            else
              45
          else
            if s<155 then
              45
            else
              if s<157 then
                45
              else
                46
        else
          if s<169 then
            if s<164 then
              if s<162 then
                46+1*(s-160)
              else
                47
            else
              if s<166 then
                47+1*(s-164)
              else
                48
          else
            if s<173 then
              49
            else
              if s<175 then
                50
              else
                if s<176 then
                  50
                else
                  50+1*(s-176)
      else
        if s<196 then
          if s<187 then
            if s<182 then
              if s<180 then
                51
              else
                51+1*(s-180)
            else
              if s<184 then
                52
              else
                52+1*(s-184)
          else
            if s<191 then
              if s<189 then
                54+1*(s-187)
              else
                55
            else
              if s<193 then
                56
              else
                if s<194 then
                  56
                else
                  57
        else
          if s<205 then
            if s<200 then
              57
            else
              if s<202 then
                56+1*(s-200)
              else
                57
          else
            if s<209 then
              58
            else
              if s<211 then
                59
              else
                if s<212 then
                  59
                else
                  59+1*(s-212)
    else
      if s<250 then
        if s<232 then
          if s<223 then
            if s<218 then
              if s<216 then
                60
              else
                60+1*(s-216)
            else
              if s<220 then
                61
              else
                if s<221 then
                  61
                else
                  62
          else
            if s<227 then
              if s<225 then
                62
              else
                63
            else
              if s<229 then
                63
              else
                64
        else
          if s<241 then
            if s<236 then
              if s<234 then
                64+1*(s-232)
              else
                65
            else
              if s<238 then
                65+1*(s-236)
              else
                66
          else
            if s<245 then
              67
            else
              if s<247 then
                68
              else
                if s<248 then
                  68
                else
                  68+1*(s-248)
      else
        if s<268 then
          if s<259 then
            if s<254 then
              if s<252 then
                69
              else
                69+1*(s-252)
            else
              if s<256 then
                70
              else
                if s<257 then
                  70
                else
                  71
          else
            if s<263 then
              if s<261 then
                71
              else
                72
            else
              if s<265 then
                72
              else
                73
        else
          if s<277 then
            if s<272 then
              if s<270 then
                73+1*(s-268)
              else
                74
            else
              if s<274 then
                74+1*(s-272)
              else
                75
          else
            if s<281 then
              76
            else
              if s<283 then
                77
              else
                if s<284 then
                  77
                else
                  77+1*(s-284)

private def links (s : Nat) : Nat :=
  if s<143 then
    0
  else
    if s<214 then
      if s<178 then
        if s<160 then
          if s<151 then
            if s<147 then
              if s<145 then
                18-18*(s-143)
              else
                18
            else
              if s<149 then
                20+1*(s-147)
              else
                22+2*(s-149)
          else
            if s<155 then
              if s<153 then
                25+1*(s-151)
              else
                26
            else
              26
        else
          26
      else
        if s<196 then
          if s<187 then
            if s<182 then
              26
            else
              if s<184 then
                26
              else
                if s<185 then
                  26
                else
                  26-2*(s-185)
          else
            if s<191 then
              if s<189 then
                25-4*(s-187)
              else
                22+2*(s-189)
            else
              if s<193 then
                20+1*(s-191)
              else
                if s<194 then
                  22
                else
                  18+2*(s-194)
        else
          if s<205 then
            if s<200 then
              if s<198 then
                21+1*(s-196)
              else
                24+1*(s-198)
            else
              26
          else
            26
    else
      26

private def widths (s p : Nat) : Nat :=
  match (List.range (p-8)).find? (fun j => !(detour s (degrees s) p (7+j))) with
  | some j => 8+j
  | none => max 8 p

private def thresholds (s p : Nat) : Nat :=
  let width := widths s p
  match (List.range 20).find? (fun j => decide (Enough p width (6+j))) with
  | some j => 7+j
  | none => 0

private theorem slice_0 :
    FiniteBooleanRows.slice 286 8 (row 36 values degrees links thresholds widths) 0=true := by decide +kernel

private theorem slice_1 :
    FiniteBooleanRows.slice 286 8 (row 36 values degrees links thresholds widths) 1=true := by decide +kernel

private theorem slice_2 :
    FiniteBooleanRows.slice 286 8 (row 36 values degrees links thresholds widths) 2=true := by decide +kernel

private theorem slice_3 :
    FiniteBooleanRows.slice 286 8 (row 36 values degrees links thresholds widths) 3=true := by decide +kernel

private theorem slice_4 :
    FiniteBooleanRows.slice 286 8 (row 36 values degrees links thresholds widths) 4=true := by decide +kernel

private theorem slice_5 :
    FiniteBooleanRows.slice 286 8 (row 36 values degrees links thresholds widths) 5=true := by decide +kernel

private theorem slice_6 :
    FiniteBooleanRows.slice 286 8 (row 36 values degrees links thresholds widths) 6=true := by decide +kernel

private theorem slice_7 :
    FiniteBooleanRows.slice 286 8 (row 36 values degrees links thresholds widths) 7=true := by decide +kernel

private theorem slice_8 :
    FiniteBooleanRows.slice 286 8 (row 36 values degrees links thresholds widths) 8=true := by decide +kernel

private theorem slice_9 :
    FiniteBooleanRows.slice 286 8 (row 36 values degrees links thresholds widths) 9=true := by decide +kernel

private theorem slice_10 :
    FiniteBooleanRows.slice 286 8 (row 36 values degrees links thresholds widths) 10=true := by decide +kernel

private theorem slice_11 :
    FiniteBooleanRows.slice 286 8 (row 36 values degrees links thresholds widths) 11=true := by decide +kernel

private theorem slice_12 :
    FiniteBooleanRows.slice 286 8 (row 36 values degrees links thresholds widths) 12=true := by decide +kernel

private theorem slice_13 :
    FiniteBooleanRows.slice 286 8 (row 36 values degrees links thresholds widths) 13=true := by decide +kernel

private theorem slice_14 :
    FiniteBooleanRows.slice 286 8 (row 36 values degrees links thresholds widths) 14=true := by decide +kernel

private theorem slice_15 :
    FiniteBooleanRows.slice 286 8 (row 36 values degrees links thresholds widths) 15=true := by decide +kernel

private theorem slice_16 :
    FiniteBooleanRows.slice 286 8 (row 36 values degrees links thresholds widths) 16=true := by decide +kernel

private theorem slice_17 :
    FiniteBooleanRows.slice 286 8 (row 36 values degrees links thresholds widths) 17=true := by decide +kernel

private theorem slice_18 :
    FiniteBooleanRows.slice 286 8 (row 36 values degrees links thresholds widths) 18=true := by decide +kernel

private theorem slice_19 :
    FiniteBooleanRows.slice 286 8 (row 36 values degrees links thresholds widths) 19=true := by decide +kernel

private theorem slice_20 :
    FiniteBooleanRows.slice 286 8 (row 36 values degrees links thresholds widths) 20=true := by decide +kernel

private theorem slice_21 :
    FiniteBooleanRows.slice 286 8 (row 36 values degrees links thresholds widths) 21=true := by decide +kernel

private theorem slice_22 :
    FiniteBooleanRows.slice 286 8 (row 36 values degrees links thresholds widths) 22=true := by decide +kernel

private theorem slice_23 :
    FiniteBooleanRows.slice 286 8 (row 36 values degrees links thresholds widths) 23=true := by decide +kernel

private theorem slice_24 :
    FiniteBooleanRows.slice 286 8 (row 36 values degrees links thresholds widths) 24=true := by decide +kernel

private theorem slice_25 :
    FiniteBooleanRows.slice 286 8 (row 36 values degrees links thresholds widths) 25=true := by decide +kernel

private theorem slice_26 :
    FiniteBooleanRows.slice 286 8 (row 36 values degrees links thresholds widths) 26=true := by decide +kernel

private theorem slice_27 :
    FiniteBooleanRows.slice 286 8 (row 36 values degrees links thresholds widths) 27=true := by decide +kernel

private theorem slice_28 :
    FiniteBooleanRows.slice 286 8 (row 36 values degrees links thresholds widths) 28=true := by decide +kernel

private theorem slice_29 :
    FiniteBooleanRows.slice 286 8 (row 36 values degrees links thresholds widths) 29=true := by decide +kernel

private theorem slice_30 :
    FiniteBooleanRows.slice 286 8 (row 36 values degrees links thresholds widths) 30=true := by decide +kernel

private theorem slice_31 :
    FiniteBooleanRows.slice 286 8 (row 36 values degrees links thresholds widths) 31=true := by decide +kernel

private theorem slice_32 :
    FiniteBooleanRows.slice 286 8 (row 36 values degrees links thresholds widths) 32=true := by decide +kernel

private theorem slice_33 :
    FiniteBooleanRows.slice 286 8 (row 36 values degrees links thresholds widths) 33=true := by decide +kernel

private theorem slice_34 :
    FiniteBooleanRows.slice 286 8 (row 36 values degrees links thresholds widths) 34=true := by decide +kernel

private theorem slice_35 :
    FiniteBooleanRows.slice 286 8 (row 36 values degrees links thresholds widths) 35=true := by decide +kernel

private theorem rows : (List.range (order 36+1)).all (row 36 values degrees links thresholds widths)=true := by
  apply FiniteBooleanRows.of_slices (width := 8) (by decide)
  intro i within
  change i<36 at within
  have alternatives : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14
    ∨ i=15 ∨ i=16 ∨ i=17 ∨ i=18 ∨ i=19 ∨ i=20 ∨ i=21 ∨ i=22 ∨ i=23 ∨ i=24 ∨ i=25 ∨ i=26 ∨ i=27 ∨
    i=28 ∨ i=29 ∨ i=30 ∨ i=31 ∨ i=32 ∨ i=33 ∨ i=34 ∨ i=35 := by omega
  rcases alternatives with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl
  · exact slice_0
  · exact slice_1
  · exact slice_2
  · exact slice_3
  · exact slice_4
  · exact slice_5
  · exact slice_6
  · exact slice_7
  · exact slice_8
  · exact slice_9
  · exact slice_10
  · exact slice_11
  · exact slice_12
  · exact slice_13
  · exact slice_14
  · exact slice_15
  · exact slice_16
  · exact slice_17
  · exact slice_18
  · exact slice_19
  · exact slice_20
  · exact slice_21
  · exact slice_22
  · exact slice_23
  · exact slice_24
  · exact slice_25
  · exact slice_26
  · exact slice_27
  · exact slice_28
  · exact slice_29
  · exact slice_30
  · exact slice_31
  · exact slice_32
  · exact slice_33
  · exact slice_34
  · exact slice_35

theorem profile : Nonempty (Schedule 36) :=
  from_rows 36 rfl values degrees links thresholds widths rows (by decide +kernel)

#print axioms profile

end Erdos556External.TeamC72Data
