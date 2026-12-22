module
import all Erdos556External.EvenAdaptiveProfileRows
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini. Private adaptive profile for the half-length 39. -/
namespace Erdos556External.EvenAdaptiveProfileData39

open Erdos556External.Even47Numerics (order pairs)
open Erdos556External.EvenAdaptiveProfileRows
open Erdos556External.EvenAdaptiveDetourNumbers (detour)
open Erdos556External.EvenDepartureSpan (Enough)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

private def values (s : Nat) : Nat :=
  if s<155 then
    if s<77 then
      if s<38 then
        if s<19 then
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
            if s<14 then
              if s<11 then
                36+9*(s-9)
              else
                if s<12 then
                  55
                else
                  66+12*(s-12)
            else
              if s<16 then
                91+14*(s-14)
              else
                if s<17 then
                  120
                else
                  136+17*(s-17)
        else
          if s<28 then
            if s<23 then
              if s<21 then
                171+19*(s-19)
              else
                210+21*(s-21)
            else
              if s<25 then
                253+23*(s-23)
              else
                if s<26 then
                  300
                else
                  325+26*(s-26)
          else
            if s<33 then
              if s<30 then
                378+28*(s-28)
              else
                if s<31 then
                  435
                else
                  465+31*(s-31)
            else
              if s<35 then
                528+33*(s-33)
              else
                if s<36 then
                  595
                else
                  630+36*(s-36)
      else
        if s<57 then
          if s<47 then
            if s<42 then
              if s<40 then
                703+38*(s-38)
              else
                780+40*(s-40)
            else
              if s<44 then
                861+42*(s-42)
              else
                if s<45 then
                  946
                else
                  990+45*(s-45)
          else
            if s<52 then
              if s<49 then
                1081+47*(s-47)
              else
                if s<50 then
                  1176
                else
                  1225+50*(s-50)
            else
              if s<54 then
                1326+52*(s-52)
              else
                if s<55 then
                  1431
                else
                  1485+55*(s-55)
        else
          if s<67 then
            if s<62 then
              if s<59 then
                1596+57*(s-57)
              else
                if s<60 then
                  1711
                else
                  1770+60*(s-60)
            else
              if s<64 then
                1891+62*(s-62)
              else
                if s<65 then
                  2016
                else
                  2080+65*(s-65)
          else
            if s<72 then
              if s<69 then
                2211+67*(s-67)
              else
                if s<70 then
                  2346
                else
                  2415+70*(s-70)
            else
              if s<74 then
                2556+72*(s-72)
              else
                if s<75 then
                  2701
                else
                  2775+75*(s-75)
    else
      if s<116 then
        if s<96 then
          if s<86 then
            if s<81 then
              if s<79 then
                2926+1*(s-77)
              else
                2929+3*(s-79)
            else
              if s<83 then
                2936+5*(s-81)
              else
                if s<84 then
                  2947
                else
                  2954+8*(s-84)
          else
            if s<91 then
              if s<88 then
                2971+10*(s-86)
              else
                if s<89 then
                  2992
                else
                  3004+13*(s-89)
            else
              if s<93 then
                3031+15*(s-91)
              else
                if s<94 then
                  3062
                else
                  3079+18*(s-94)
        else
          if s<106 then
            if s<101 then
              if s<98 then
                3116+20*(s-96)
              else
                if s<99 then
                  3157
                else
                  3179+23*(s-99)
            else
              if s<103 then
                3226+25*(s-101)
              else
                if s<104 then
                  3277
                else
                  3304+28*(s-104)
          else
            if s<111 then
              if s<108 then
                3361+30*(s-106)
              else
                if s<109 then
                  3422
                else
                  3454+33*(s-109)
            else
              if s<113 then
                3521+35*(s-111)
              else
                if s<114 then
                  3592
                else
                  3629+38*(s-114)
      else
        if s<135 then
          if s<125 then
            if s<120 then
              if s<118 then
                3706+40*(s-116)
              else
                3787+42*(s-118)
            else
              if s<122 then
                3872+44*(s-120)
              else
                if s<123 then
                  3961
                else
                  4007+47*(s-123)
          else
            if s<130 then
              if s<127 then
                4102+49*(s-125)
              else
                if s<128 then
                  4201
                else
                  4252+52*(s-128)
            else
              if s<132 then
                4357+54*(s-130)
              else
                if s<133 then
                  4466
                else
                  4522+57*(s-133)
        else
          if s<145 then
            if s<140 then
              if s<137 then
                4637+59*(s-135)
              else
                if s<138 then
                  4756
                else
                  4817+62*(s-138)
            else
              if s<142 then
                4942+64*(s-140)
              else
                if s<143 then
                  5071
                else
                  5137+67*(s-143)
          else
            if s<150 then
              if s<147 then
                5272+69*(s-145)
              else
                if s<148 then
                  5411
                else
                  5482+72*(s-148)
            else
              if s<152 then
                5627+74*(s-150)
              else
                if s<153 then
                  5776
                else
                  5852+77*(s-153)
  else
    if s<232 then
      if s<193 then
        if s<174 then
          if s<164 then
            if s<159 then
              5991+47*(s-155)
            else
              if s<161 then
                6179+47*(s-159)
              else
                6272+46*(s-161)
          else
            if s<169 then
              6410+47*(s-164)
            else
              if s<171 then
                6646+48*(s-169)
              else
                if s<172 then
                  6742
                else
                  6790+49*(s-172)
        else
          if s<183 then
            if s<178 then
              if s<176 then
                6888+49*(s-174)
              else
                6986+50*(s-176)
            else
              if s<180 then
                7086+50*(s-178)
              else
                7186+51*(s-180)
          else
            if s<188 then
              if s<185 then
                7339+51*(s-183)
              else
                7442+52*(s-185)
            else
              7598+53*(s-188)
      else
        if s<212 then
          if s<202 then
            if s<197 then
              7864+54*(s-193)
            else
              if s<199 then
                8081+55*(s-197)
              else
                if s<200 then
                  8191
                else
                  8246+56*(s-200)
          else
            if s<207 then
              if s<204 then
                8358+56*(s-202)
              else
                8470+57*(s-204)
            else
              if s<209 then
                8641+59*(s-207)
              else
                if s<210 then
                  8759
                else
                  8818+60*(s-210)
        else
          if s<222 then
            if s<217 then
              if s<214 then
                8938+60*(s-212)
              else
                9058+59*(s-214)
            else
              if s<219 then
                9236+60*(s-217)
              else
                if s<220 then
                  9356
                else
                  9416+61*(s-220)
          else
            if s<227 then
              if s<224 then
                9538+61*(s-222)
              else
                9660+62*(s-224)
            else
              if s<229 then
                9846+62*(s-227)
              else
                9971+63*(s-229)
    else
      if s<271 then
        if s<251 then
          if s<241 then
            if s<236 then
              10160+64*(s-232)
            else
              10416+65*(s-236)
          else
            if s<246 then
              if s<243 then
                10742+66*(s-241)
              else
                if s<244 then
                  10874
                else
                  10940+67*(s-244)
            else
              if s<248 then
                11074+67*(s-246)
              else
                11208+68*(s-248)
        else
          if s<261 then
            if s<256 then
              if s<253 then
                11412+68*(s-251)
              else
                11549+69*(s-253)
            else
              11756+70*(s-256)
          else
            if s<266 then
              if s<263 then
                12107+71*(s-261)
              else
                if s<264 then
                  12249
                else
                  12320+72*(s-264)
            else
              if s<268 then
                12464+72*(s-266)
              else
                12608+73*(s-268)
      else
        if s<290 then
          if s<280 then
            if s<275 then
              if s<273 then
                12827+73*(s-271)
              else
                12974+74*(s-273)
            else
              if s<277 then
                13122+74*(s-275)
              else
                13271+75*(s-277)
          else
            if s<285 then
              13496+76*(s-280)
            else
              if s<287 then
                13877+77*(s-285)
              else
                if s<288 then
                  14031
                else
                  14108+78*(s-288)
        else
          if s<300 then
            if s<295 then
              if s<292 then
                14264+78*(s-290)
              else
                14420+79*(s-292)
            else
              if s<297 then
                14657+79*(s-295)
              else
                14816+80*(s-297)
          else
            if s<305 then
              15056+81*(s-300)
            else
              if s<307 then
                15462+82*(s-305)
              else
                if s<308 then
                  15626
                else
                  15708+83*(s-308)

private def degrees (s : Nat) : Nat :=
  if s<155 then
    0
  else
    if s<232 then
      if s<193 then
        if s<174 then
          if s<164 then
            if s<159 then
              if s<157 then
                49-1*(s-155)
              else
                48
            else
              if s<161 then
                48
              else
                47
          else
            if s<169 then
              if s<166 then
                47+1*(s-164)
              else
                48
            else
              if s<171 then
                49
              else
                if s<172 then
                  49
                else
                  49+1*(s-172)
        else
          if s<183 then
            if s<178 then
              if s<176 then
                50
              else
                50+1*(s-176)
            else
              if s<180 then
                51
              else
                if s<181 then
                  51
                else
                  52
          else
            if s<188 then
              if s<185 then
                52
              else
                53
            else
              if s<190 then
                53+1*(s-188)
              else
                54
      else
        if s<212 then
          if s<202 then
            if s<197 then
              55
            else
              if s<199 then
                56
              else
                if s<200 then
                  56
                else
                  56+1*(s-200)
          else
            if s<207 then
              if s<204 then
                57
              else
                if s<205 then
                  57
                else
                  58
            else
              if s<209 then
                58+2*(s-207)
              else
                if s<210 then
                  60
                else
                  60+1*(s-210)
        else
          if s<222 then
            if s<217 then
              if s<214 then
                61
              else
                if s<215 then
                  61
                else
                  60
            else
              if s<219 then
                61
              else
                if s<220 then
                  61
                else
                  61+1*(s-220)
          else
            if s<227 then
              if s<224 then
                62
              else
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
      if s<271 then
        if s<251 then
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
            if s<246 then
              if s<243 then
                67
              else
                if s<244 then
                  67
                else
                  67+1*(s-244)
            else
              if s<248 then
                68
              else
                if s<249 then
                  68
                else
                  69
        else
          if s<261 then
            if s<256 then
              if s<253 then
                69
              else
                70
            else
              if s<258 then
                70+1*(s-256)
              else
                71
          else
            if s<266 then
              if s<263 then
                72
              else
                if s<264 then
                  72
                else
                  72+1*(s-264)
            else
              if s<268 then
                73
              else
                if s<269 then
                  73
                else
                  74
      else
        if s<290 then
          if s<280 then
            if s<275 then
              if s<273 then
                74
              else
                75
            else
              if s<277 then
                75
              else
                76
          else
            if s<285 then
              if s<282 then
                76+1*(s-280)
              else
                77
            else
              if s<287 then
                78
              else
                if s<288 then
                  78
                else
                  78+1*(s-288)
        else
          if s<300 then
            if s<295 then
              if s<292 then
                79
              else
                if s<293 then
                  79
                else
                  80
            else
              if s<297 then
                80
              else
                81
          else
            if s<305 then
              if s<302 then
                81+1*(s-300)
              else
                82
            else
              if s<307 then
                83
              else
                if s<308 then
                  83
                else
                  83+1*(s-308)

private def links (s : Nat) : Nat :=
  if s<155 then
    0
  else
    if s<232 then
      if s<193 then
        if s<174 then
          if s<164 then
            if s<159 then
              if s<157 then
                18+2*(s-155)
              else
                21+1*(s-157)
            else
              if s<161 then
                24
              else
                26
          else
            26
        else
          26
      else
        if s<212 then
          if s<202 then
            26
          else
            if s<207 then
              26
            else
              if s<209 then
                26-2*(s-207)
              else
                if s<210 then
                  24
                else
                  25-1*(s-210)
        else
          if s<222 then
            if s<217 then
              if s<214 then
                24
              else
                if s<215 then
                  25
                else
                  26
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
    FiniteBooleanRows.slice 310 8 (row 39 values degrees links thresholds widths) 0=true := by decide +kernel

private theorem slice_1 :
    FiniteBooleanRows.slice 310 8 (row 39 values degrees links thresholds widths) 1=true := by decide +kernel

private theorem slice_2 :
    FiniteBooleanRows.slice 310 8 (row 39 values degrees links thresholds widths) 2=true := by decide +kernel

private theorem slice_3 :
    FiniteBooleanRows.slice 310 8 (row 39 values degrees links thresholds widths) 3=true := by decide +kernel

private theorem slice_4 :
    FiniteBooleanRows.slice 310 8 (row 39 values degrees links thresholds widths) 4=true := by decide +kernel

private theorem slice_5 :
    FiniteBooleanRows.slice 310 8 (row 39 values degrees links thresholds widths) 5=true := by decide +kernel

private theorem slice_6 :
    FiniteBooleanRows.slice 310 8 (row 39 values degrees links thresholds widths) 6=true := by decide +kernel

private theorem slice_7 :
    FiniteBooleanRows.slice 310 8 (row 39 values degrees links thresholds widths) 7=true := by decide +kernel

private theorem slice_8 :
    FiniteBooleanRows.slice 310 8 (row 39 values degrees links thresholds widths) 8=true := by decide +kernel

private theorem slice_9 :
    FiniteBooleanRows.slice 310 8 (row 39 values degrees links thresholds widths) 9=true := by decide +kernel

private theorem slice_10 :
    FiniteBooleanRows.slice 310 8 (row 39 values degrees links thresholds widths) 10=true := by decide +kernel

private theorem slice_11 :
    FiniteBooleanRows.slice 310 8 (row 39 values degrees links thresholds widths) 11=true := by decide +kernel

private theorem slice_12 :
    FiniteBooleanRows.slice 310 8 (row 39 values degrees links thresholds widths) 12=true := by decide +kernel

private theorem slice_13 :
    FiniteBooleanRows.slice 310 8 (row 39 values degrees links thresholds widths) 13=true := by decide +kernel

private theorem slice_14 :
    FiniteBooleanRows.slice 310 8 (row 39 values degrees links thresholds widths) 14=true := by decide +kernel

private theorem slice_15 :
    FiniteBooleanRows.slice 310 8 (row 39 values degrees links thresholds widths) 15=true := by decide +kernel

private theorem slice_16 :
    FiniteBooleanRows.slice 310 8 (row 39 values degrees links thresholds widths) 16=true := by decide +kernel

private theorem slice_17 :
    FiniteBooleanRows.slice 310 8 (row 39 values degrees links thresholds widths) 17=true := by decide +kernel

private theorem slice_18 :
    FiniteBooleanRows.slice 310 8 (row 39 values degrees links thresholds widths) 18=true := by decide +kernel

private theorem slice_19 :
    FiniteBooleanRows.slice 310 8 (row 39 values degrees links thresholds widths) 19=true := by decide +kernel

private theorem slice_20 :
    FiniteBooleanRows.slice 310 8 (row 39 values degrees links thresholds widths) 20=true := by decide +kernel

private theorem slice_21 :
    FiniteBooleanRows.slice 310 8 (row 39 values degrees links thresholds widths) 21=true := by decide +kernel

private theorem slice_22 :
    FiniteBooleanRows.slice 310 8 (row 39 values degrees links thresholds widths) 22=true := by decide +kernel

private theorem slice_23 :
    FiniteBooleanRows.slice 310 8 (row 39 values degrees links thresholds widths) 23=true := by decide +kernel

private theorem slice_24 :
    FiniteBooleanRows.slice 310 8 (row 39 values degrees links thresholds widths) 24=true := by decide +kernel

private theorem slice_25 :
    FiniteBooleanRows.slice 310 8 (row 39 values degrees links thresholds widths) 25=true := by decide +kernel

private theorem slice_26 :
    FiniteBooleanRows.slice 310 8 (row 39 values degrees links thresholds widths) 26=true := by decide +kernel

private theorem slice_27 :
    FiniteBooleanRows.slice 310 8 (row 39 values degrees links thresholds widths) 27=true := by decide +kernel

private theorem slice_28 :
    FiniteBooleanRows.slice 310 8 (row 39 values degrees links thresholds widths) 28=true := by decide +kernel

private theorem slice_29 :
    FiniteBooleanRows.slice 310 8 (row 39 values degrees links thresholds widths) 29=true := by decide +kernel

private theorem slice_30 :
    FiniteBooleanRows.slice 310 8 (row 39 values degrees links thresholds widths) 30=true := by decide +kernel

private theorem slice_31 :
    FiniteBooleanRows.slice 310 8 (row 39 values degrees links thresholds widths) 31=true := by decide +kernel

private theorem slice_32 :
    FiniteBooleanRows.slice 310 8 (row 39 values degrees links thresholds widths) 32=true := by decide +kernel

private theorem slice_33 :
    FiniteBooleanRows.slice 310 8 (row 39 values degrees links thresholds widths) 33=true := by decide +kernel

private theorem slice_34 :
    FiniteBooleanRows.slice 310 8 (row 39 values degrees links thresholds widths) 34=true := by decide +kernel

private theorem slice_35 :
    FiniteBooleanRows.slice 310 8 (row 39 values degrees links thresholds widths) 35=true := by decide +kernel

private theorem slice_36 :
    FiniteBooleanRows.slice 310 8 (row 39 values degrees links thresholds widths) 36=true := by decide +kernel

private theorem slice_37 :
    FiniteBooleanRows.slice 310 8 (row 39 values degrees links thresholds widths) 37=true := by decide +kernel

private theorem slice_38 :
    FiniteBooleanRows.slice 310 8 (row 39 values degrees links thresholds widths) 38=true := by decide +kernel

private theorem rows : (List.range (order 39+1)).all (row 39 values degrees links thresholds widths)=true := by
  apply FiniteBooleanRows.of_slices (width := 8) (by decide)
  intro i within
  change i<39 at within
  have alternatives : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14
    ∨ i=15 ∨ i=16 ∨ i=17 ∨ i=18 ∨ i=19 ∨ i=20 ∨ i=21 ∨ i=22 ∨ i=23 ∨ i=24 ∨ i=25 ∨ i=26 ∨ i=27 ∨
    i=28 ∨ i=29 ∨ i=30 ∨ i=31 ∨ i=32 ∨ i=33 ∨ i=34 ∨ i=35 ∨ i=36 ∨ i=37 ∨ i=38 := by omega
  rcases alternatives with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact slice_38

theorem profile : Nonempty (Schedule 39) :=
  from_rows 39 (by decide) values degrees links thresholds widths rows (by decide +kernel)

#print axioms profile

end Erdos556External.EvenAdaptiveProfileData39
