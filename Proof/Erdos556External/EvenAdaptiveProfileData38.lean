module
import all Erdos556External.EvenAdaptiveProfileRows
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini. Private adaptive profile for the half-length 38. -/
namespace Erdos556External.EvenAdaptiveProfileData38

open Erdos556External.Even47Numerics (order pairs)
open Erdos556External.EvenAdaptiveProfileRows
open Erdos556External.EvenAdaptiveDetourNumbers (detour)
open Erdos556External.EvenDepartureSpan (Enough)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

private def values (s : Nat) : Nat :=
  if s<151 then
    if s<75 then
      if s<37 then
        if s<18 then
          if s<9 then
            if s<4 then
              if s<2 then
                0
              else
                1+2*(s-2)
            else
              if s<6 then
                6+4*(s-4)
              else
                if s<7 then
                  15
                else
                  21+7*(s-7)
          else
            if s<13 then
              if s<11 then
                36+9*(s-9)
              else
                55+11*(s-11)
            else
              if s<15 then
                78+13*(s-13)
              else
                if s<16 then
                  105
                else
                  120+16*(s-16)
        else
          if s<27 then
            if s<22 then
              if s<20 then
                153+18*(s-18)
              else
                190+20*(s-20)
            else
              if s<24 then
                231+22*(s-22)
              else
                if s<25 then
                  276
                else
                  300+25*(s-25)
          else
            if s<32 then
              if s<29 then
                351+27*(s-27)
              else
                if s<30 then
                  406
                else
                  435+30*(s-30)
            else
              if s<34 then
                496+32*(s-32)
              else
                if s<35 then
                  561
                else
                  595+35*(s-35)
      else
        if s<56 then
          if s<46 then
            if s<41 then
              if s<39 then
                666+37*(s-37)
              else
                741+39*(s-39)
            else
              if s<43 then
                820+41*(s-41)
              else
                if s<44 then
                  903
                else
                  946+44*(s-44)
          else
            if s<51 then
              if s<48 then
                1035+46*(s-46)
              else
                if s<49 then
                  1128
                else
                  1176+49*(s-49)
            else
              if s<53 then
                1275+51*(s-51)
              else
                if s<54 then
                  1378
                else
                  1431+54*(s-54)
        else
          if s<65 then
            if s<60 then
              if s<58 then
                1540+56*(s-56)
              else
                1653+58*(s-58)
            else
              if s<62 then
                1770+60*(s-60)
              else
                if s<63 then
                  1891
                else
                  1953+63*(s-63)
          else
            if s<70 then
              if s<67 then
                2080+65*(s-65)
              else
                if s<68 then
                  2211
                else
                  2278+68*(s-68)
            else
              if s<72 then
                2415+70*(s-70)
              else
                if s<73 then
                  2556
                else
                  2628+73*(s-73)
    else
      if s<113 then
        if s<94 then
          if s<84 then
            if s<79 then
              if s<77 then
                2775+1*(s-75)
              else
                2778+3*(s-77)
            else
              if s<81 then
                2785+5*(s-79)
              else
                if s<82 then
                  2796
                else
                  2803+8*(s-82)
          else
            if s<89 then
              if s<86 then
                2820+10*(s-84)
              else
                if s<87 then
                  2841
                else
                  2853+13*(s-87)
            else
              if s<91 then
                2880+15*(s-89)
              else
                if s<92 then
                  2911
                else
                  2928+18*(s-92)
        else
          if s<103 then
            if s<98 then
              if s<96 then
                2965+20*(s-94)
              else
                3006+22*(s-96)
            else
              if s<100 then
                3051+24*(s-98)
              else
                if s<101 then
                  3100
                else
                  3126+27*(s-101)
          else
            if s<108 then
              if s<105 then
                3181+29*(s-103)
              else
                if s<106 then
                  3240
                else
                  3271+32*(s-106)
            else
              if s<110 then
                3336+34*(s-108)
              else
                if s<111 then
                  3405
                else
                  3441+37*(s-111)
      else
        if s<132 then
          if s<122 then
            if s<117 then
              if s<115 then
                3516+39*(s-113)
              else
                3595+41*(s-115)
            else
              if s<119 then
                3678+43*(s-117)
              else
                if s<120 then
                  3765
                else
                  3810+46*(s-120)
          else
            if s<127 then
              if s<124 then
                3903+48*(s-122)
              else
                if s<125 then
                  4000
                else
                  4050+51*(s-125)
            else
              if s<129 then
                4153+53*(s-127)
              else
                if s<130 then
                  4260
                else
                  4315+56*(s-130)
        else
          if s<141 then
            if s<136 then
              if s<134 then
                4428+58*(s-132)
              else
                4545+60*(s-134)
            else
              if s<138 then
                4666+62*(s-136)
              else
                if s<139 then
                  4791
                else
                  4855+65*(s-139)
          else
            if s<146 then
              if s<143 then
                4986+67*(s-141)
              else
                if s<144 then
                  5121
                else
                  5190+70*(s-144)
            else
              if s<148 then
                5331+72*(s-146)
              else
                if s<149 then
                  5476
                else
                  5550+75*(s-149)
  else
    if s<226 then
      if s<188 then
        if s<169 then
          if s<160 then
            if s<155 then
              5689+46*(s-151)
            else
              if s<157 then
                5873+46*(s-155)
              else
                5964+45*(s-157)
          else
            if s<164 then
              6099+46*(s-160)
            else
              6283+47*(s-164)
        else
          if s<178 then
            if s<173 then
              6519+48*(s-169)
            else
              if s<175 then
                6712+49*(s-173)
              else
                if s<176 then
                  6810
                else
                  6859+50*(s-176)
          else
            if s<183 then
              if s<180 then
                6959+50*(s-178)
              else
                7059+51*(s-180)
            else
              if s<185 then
                7212+51*(s-183)
              else
                7315+52*(s-185)
      else
        if s<207 then
          if s<197 then
            if s<192 then
              7471+53*(s-188)
            else
              7683+54*(s-192)
          else
            if s<202 then
              if s<199 then
                7954+55*(s-197)
              else
                if s<200 then
                  8064
                else
                  8119+57*(s-200)
            else
              if s<204 then
                8233+57*(s-202)
              else
                8348+58*(s-204)
        else
          if s<216 then
            if s<211 then
              8522+59*(s-207)
            else
              if s<213 then
                8757+58*(s-211)
              else
                8874+59*(s-213)
          else
            if s<221 then
              9051+60*(s-216)
            else
              if s<223 then
                9352+61*(s-221)
              else
                if s<224 then
                  9474
                else
                  9535+62*(s-224)
    else
      if s<264 then
        if s<245 then
          if s<235 then
            if s<230 then
              if s<228 then
                9659+62*(s-226)
              else
                9783+63*(s-228)
            else
              if s<232 then
                9909+63*(s-230)
              else
                10035+64*(s-232)
          else
            if s<240 then
              if s<237 then
                10227+64*(s-235)
              else
                10356+65*(s-237)
            else
              10551+66*(s-240)
        else
          if s<254 then
            if s<249 then
              10882+67*(s-245)
            else
              if s<251 then
                11151+68*(s-249)
              else
                if s<252 then
                  11287
                else
                  11355+69*(s-252)
          else
            if s<259 then
              if s<256 then
                11493+69*(s-254)
              else
                11631+70*(s-256)
            else
              if s<261 then
                11841+70*(s-259)
              else
                11982+71*(s-261)
      else
        if s<283 then
          if s<273 then
            if s<268 then
              12195+72*(s-264)
            else
              12483+73*(s-268)
          else
            if s<278 then
              if s<275 then
                12849+74*(s-273)
              else
                if s<276 then
                  12997
                else
                  13071+75*(s-276)
            else
              if s<280 then
                13221+75*(s-278)
              else
                13371+76*(s-280)
        else
          if s<292 then
            if s<287 then
              if s<285 then
                13599+76*(s-283)
              else
                13752+77*(s-285)
            else
              if s<289 then
                13906+77*(s-287)
              else
                14061+78*(s-289)
          else
            if s<297 then
              14295+79*(s-292)
            else
              if s<299 then
                14691+80*(s-297)
              else
                if s<300 then
                  14851
                else
                  14931+81*(s-300)

private def degrees (s : Nat) : Nat :=
  if s<151 then
    0
  else
    if s<226 then
      if s<188 then
        if s<169 then
          if s<160 then
            if s<155 then
              47
            else
              if s<157 then
                47
              else
                46
          else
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
          if s<178 then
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
            if s<183 then
              if s<180 then
                51
              else
                if s<181 then
                  51
                else
                  52
            else
              if s<185 then
                52
              else
                53
      else
        if s<207 then
          if s<197 then
            if s<192 then
              if s<190 then
                53+1*(s-188)
              else
                54
            else
              if s<194 then
                54+1*(s-192)
              else
                55
          else
            if s<202 then
              if s<199 then
                56
              else
                if s<200 then
                  56
                else
                  56+2*(s-200)
            else
              if s<204 then
                58
              else
                59
        else
          if s<216 then
            if s<211 then
              if s<209 then
                59+1*(s-207)
              else
                60
            else
              if s<213 then
                59
              else
                60
          else
            if s<221 then
              if s<218 then
                60+1*(s-216)
              else
                61
            else
              if s<223 then
                62
              else
                if s<224 then
                  62
                else
                  62+1*(s-224)
    else
      if s<264 then
        if s<245 then
          if s<235 then
            if s<230 then
              if s<228 then
                63
              else
                63+1*(s-228)
            else
              if s<232 then
                64
              else
                if s<233 then
                  64
                else
                  65
          else
            if s<240 then
              if s<237 then
                65
              else
                66
            else
              if s<242 then
                66+1*(s-240)
              else
                67
        else
          if s<254 then
            if s<249 then
              68
            else
              if s<251 then
                69
              else
                if s<252 then
                  69
                else
                  69+1*(s-252)
          else
            if s<259 then
              if s<256 then
                70
              else
                if s<257 then
                  70
                else
                  71
            else
              if s<261 then
                71
              else
                72
      else
        if s<283 then
          if s<273 then
            if s<268 then
              if s<266 then
                72+1*(s-264)
              else
                73
            else
              if s<270 then
                73+1*(s-268)
              else
                74
          else
            if s<278 then
              if s<275 then
                75
              else
                if s<276 then
                  75
                else
                  75+1*(s-276)
            else
              if s<280 then
                76
              else
                if s<281 then
                  76
                else
                  77
        else
          if s<292 then
            if s<287 then
              if s<285 then
                77
              else
                78
            else
              if s<289 then
                78
              else
                79
          else
            if s<297 then
              if s<294 then
                79+1*(s-292)
              else
                80
            else
              if s<299 then
                81
              else
                if s<300 then
                  81
                else
                  81+1*(s-300)

private def links (s : Nat) : Nat :=
  if s<151 then
    0
  else
    if s<226 then
      if s<188 then
        if s<169 then
          if s<160 then
            if s<155 then
              if s<153 then
                18+2*(s-151)
              else
                21+1*(s-153)
            else
              if s<157 then
                22+1*(s-155)
              else
                26
          else
            26
        else
          26
      else
        if s<207 then
          if s<197 then
            26
          else
            if s<202 then
              if s<199 then
                26
              else
                if s<200 then
                  26
                else
                  26-2*(s-200)
            else
              if s<204 then
                24+1*(s-202)
              else
                if s<205 then
                  23
                else
                  24
        else
          if s<216 then
            if s<211 then
              if s<209 then
                25-2*(s-207)
              else
                24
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
    FiniteBooleanRows.slice 302 8 (row 38 values degrees links thresholds widths) 0=true := by decide +kernel

private theorem slice_1 :
    FiniteBooleanRows.slice 302 8 (row 38 values degrees links thresholds widths) 1=true := by decide +kernel

private theorem slice_2 :
    FiniteBooleanRows.slice 302 8 (row 38 values degrees links thresholds widths) 2=true := by decide +kernel

private theorem slice_3 :
    FiniteBooleanRows.slice 302 8 (row 38 values degrees links thresholds widths) 3=true := by decide +kernel

private theorem slice_4 :
    FiniteBooleanRows.slice 302 8 (row 38 values degrees links thresholds widths) 4=true := by decide +kernel

private theorem slice_5 :
    FiniteBooleanRows.slice 302 8 (row 38 values degrees links thresholds widths) 5=true := by decide +kernel

private theorem slice_6 :
    FiniteBooleanRows.slice 302 8 (row 38 values degrees links thresholds widths) 6=true := by decide +kernel

private theorem slice_7 :
    FiniteBooleanRows.slice 302 8 (row 38 values degrees links thresholds widths) 7=true := by decide +kernel

private theorem slice_8 :
    FiniteBooleanRows.slice 302 8 (row 38 values degrees links thresholds widths) 8=true := by decide +kernel

private theorem slice_9 :
    FiniteBooleanRows.slice 302 8 (row 38 values degrees links thresholds widths) 9=true := by decide +kernel

private theorem slice_10 :
    FiniteBooleanRows.slice 302 8 (row 38 values degrees links thresholds widths) 10=true := by decide +kernel

private theorem slice_11 :
    FiniteBooleanRows.slice 302 8 (row 38 values degrees links thresholds widths) 11=true := by decide +kernel

private theorem slice_12 :
    FiniteBooleanRows.slice 302 8 (row 38 values degrees links thresholds widths) 12=true := by decide +kernel

private theorem slice_13 :
    FiniteBooleanRows.slice 302 8 (row 38 values degrees links thresholds widths) 13=true := by decide +kernel

private theorem slice_14 :
    FiniteBooleanRows.slice 302 8 (row 38 values degrees links thresholds widths) 14=true := by decide +kernel

private theorem slice_15 :
    FiniteBooleanRows.slice 302 8 (row 38 values degrees links thresholds widths) 15=true := by decide +kernel

private theorem slice_16 :
    FiniteBooleanRows.slice 302 8 (row 38 values degrees links thresholds widths) 16=true := by decide +kernel

private theorem slice_17 :
    FiniteBooleanRows.slice 302 8 (row 38 values degrees links thresholds widths) 17=true := by decide +kernel

private theorem slice_18 :
    FiniteBooleanRows.slice 302 8 (row 38 values degrees links thresholds widths) 18=true := by decide +kernel

private theorem slice_19 :
    FiniteBooleanRows.slice 302 8 (row 38 values degrees links thresholds widths) 19=true := by decide +kernel

private theorem slice_20 :
    FiniteBooleanRows.slice 302 8 (row 38 values degrees links thresholds widths) 20=true := by decide +kernel

private theorem slice_21 :
    FiniteBooleanRows.slice 302 8 (row 38 values degrees links thresholds widths) 21=true := by decide +kernel

private theorem slice_22 :
    FiniteBooleanRows.slice 302 8 (row 38 values degrees links thresholds widths) 22=true := by decide +kernel

private theorem slice_23 :
    FiniteBooleanRows.slice 302 8 (row 38 values degrees links thresholds widths) 23=true := by decide +kernel

private theorem slice_24 :
    FiniteBooleanRows.slice 302 8 (row 38 values degrees links thresholds widths) 24=true := by decide +kernel

private theorem slice_25 :
    FiniteBooleanRows.slice 302 8 (row 38 values degrees links thresholds widths) 25=true := by decide +kernel

private theorem slice_26 :
    FiniteBooleanRows.slice 302 8 (row 38 values degrees links thresholds widths) 26=true := by decide +kernel

private theorem slice_27 :
    FiniteBooleanRows.slice 302 8 (row 38 values degrees links thresholds widths) 27=true := by decide +kernel

private theorem slice_28 :
    FiniteBooleanRows.slice 302 8 (row 38 values degrees links thresholds widths) 28=true := by decide +kernel

private theorem slice_29 :
    FiniteBooleanRows.slice 302 8 (row 38 values degrees links thresholds widths) 29=true := by decide +kernel

private theorem slice_30 :
    FiniteBooleanRows.slice 302 8 (row 38 values degrees links thresholds widths) 30=true := by decide +kernel

private theorem slice_31 :
    FiniteBooleanRows.slice 302 8 (row 38 values degrees links thresholds widths) 31=true := by decide +kernel

private theorem slice_32 :
    FiniteBooleanRows.slice 302 8 (row 38 values degrees links thresholds widths) 32=true := by decide +kernel

private theorem slice_33 :
    FiniteBooleanRows.slice 302 8 (row 38 values degrees links thresholds widths) 33=true := by decide +kernel

private theorem slice_34 :
    FiniteBooleanRows.slice 302 8 (row 38 values degrees links thresholds widths) 34=true := by decide +kernel

private theorem slice_35 :
    FiniteBooleanRows.slice 302 8 (row 38 values degrees links thresholds widths) 35=true := by decide +kernel

private theorem slice_36 :
    FiniteBooleanRows.slice 302 8 (row 38 values degrees links thresholds widths) 36=true := by decide +kernel

private theorem slice_37 :
    FiniteBooleanRows.slice 302 8 (row 38 values degrees links thresholds widths) 37=true := by decide +kernel

private theorem rows : (List.range (order 38+1)).all (row 38 values degrees links thresholds widths)=true := by
  apply FiniteBooleanRows.of_slices (width := 8) (by decide)
  intro i within
  change i<38 at within
  have alternatives : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14
    ∨ i=15 ∨ i=16 ∨ i=17 ∨ i=18 ∨ i=19 ∨ i=20 ∨ i=21 ∨ i=22 ∨ i=23 ∨ i=24 ∨ i=25 ∨ i=26 ∨ i=27 ∨
    i=28 ∨ i=29 ∨ i=30 ∨ i=31 ∨ i=32 ∨ i=33 ∨ i=34 ∨ i=35 ∨ i=36 ∨ i=37 := by omega
  rcases alternatives with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact slice_36
  · exact slice_37

theorem profile : Nonempty (Schedule 38) :=
  from_rows 38 (by decide) values degrees links thresholds widths rows (by decide +kernel)

#print axioms profile

end Erdos556External.EvenAdaptiveProfileData38
