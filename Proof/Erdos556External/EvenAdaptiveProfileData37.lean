module
import all Erdos556External.EvenAdaptiveProfileRows
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini. Private adaptive profile for the half-length 37. -/
namespace Erdos556External.EvenAdaptiveProfileData37

open Erdos556External.Even47Numerics (order pairs)
open Erdos556External.EvenAdaptiveProfileRows
open Erdos556External.EvenAdaptiveDetourNumbers (detour)
open Erdos556External.EvenDepartureSpan (Enough)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

private def values (s : Nat) : Nat :=
  if s<147 then
    if s<73 then
      if s<36 then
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
            if s<31 then
              if s<29 then
                351+27*(s-27)
              else
                406+29*(s-29)
            else
              if s<33 then
                465+31*(s-31)
              else
                if s<34 then
                  528
                else
                  561+34*(s-34)
      else
        if s<54 then
          if s<45 then
            if s<40 then
              if s<38 then
                630+36*(s-36)
              else
                703+38*(s-38)
            else
              if s<42 then
                780+40*(s-40)
              else
                if s<43 then
                  861
                else
                  903+43*(s-43)
          else
            if s<49 then
              if s<47 then
                990+45*(s-45)
              else
                1081+47*(s-47)
            else
              if s<51 then
                1176+49*(s-49)
              else
                if s<52 then
                  1275
                else
                  1326+52*(s-52)
        else
          if s<63 then
            if s<58 then
              if s<56 then
                1431+54*(s-54)
              else
                1540+56*(s-56)
            else
              if s<60 then
                1653+58*(s-58)
              else
                if s<61 then
                  1770
                else
                  1830+61*(s-61)
          else
            if s<68 then
              if s<65 then
                1953+63*(s-63)
              else
                if s<66 then
                  2080
                else
                  2145+66*(s-66)
            else
              if s<70 then
                2278+68*(s-68)
              else
                if s<71 then
                  2415
                else
                  2485+71*(s-71)
    else
      if s<110 then
        if s<91 then
          if s<82 then
            if s<77 then
              if s<75 then
                2628+1*(s-73)
              else
                2631+3*(s-75)
            else
              if s<79 then
                2638+5*(s-77)
              else
                if s<80 then
                  2649
                else
                  2656+8*(s-80)
          else
            if s<86 then
              if s<84 then
                2673+10*(s-82)
              else
                2694+12*(s-84)
            else
              if s<88 then
                2719+14*(s-86)
              else
                if s<89 then
                  2748
                else
                  2764+17*(s-89)
        else
          if s<100 then
            if s<95 then
              if s<93 then
                2799+19*(s-91)
              else
                2838+21*(s-93)
            else
              if s<97 then
                2881+23*(s-95)
              else
                if s<98 then
                  2928
                else
                  2953+26*(s-98)
          else
            if s<105 then
              if s<102 then
                3006+28*(s-100)
              else
                if s<103 then
                  3063
                else
                  3093+31*(s-103)
            else
              if s<107 then
                3156+33*(s-105)
              else
                if s<108 then
                  3223
                else
                  3258+36*(s-108)
      else
        if s<128 then
          if s<119 then
            if s<114 then
              if s<112 then
                3331+38*(s-110)
              else
                3408+40*(s-112)
            else
              if s<116 then
                3489+42*(s-114)
              else
                if s<117 then
                  3574
                else
                  3618+45*(s-117)
          else
            if s<123 then
              if s<121 then
                3709+47*(s-119)
              else
                3804+49*(s-121)
            else
              if s<125 then
                3903+51*(s-123)
              else
                if s<126 then
                  4006
                else
                  4059+54*(s-126)
        else
          if s<137 then
            if s<132 then
              if s<130 then
                4168+56*(s-128)
              else
                4281+58*(s-130)
            else
              if s<134 then
                4398+60*(s-132)
              else
                if s<135 then
                  4519
                else
                  4581+63*(s-135)
          else
            if s<142 then
              if s<139 then
                4708+65*(s-137)
              else
                if s<140 then
                  4839
                else
                  4906+68*(s-140)
            else
              if s<144 then
                5043+70*(s-142)
              else
                if s<145 then
                  5184
                else
                  5256+73*(s-145)
  else
    if s<220 then
      if s<183 then
        if s<165 then
          if s<156 then
            if s<151 then
              5395+45*(s-147)
            else
              if s<153 then
                5575+45*(s-151)
              else
                5664+45*(s-153)
          else
            if s<160 then
              5799+45*(s-156)
            else
              5979+46*(s-160)
        else
          if s<174 then
            if s<169 then
              6210+47*(s-165)
            else
              if s<171 then
                6399+48*(s-169)
              else
                if s<172 then
                  6495
                else
                  6543+49*(s-172)
          else
            if s<178 then
              if s<176 then
                6641+49*(s-174)
              else
                6739+50*(s-176)
            else
              if s<180 then
                6839+50*(s-178)
              else
                6939+51*(s-180)
      else
        if s<201 then
          if s<192 then
            if s<187 then
              if s<185 then
                7092+51*(s-183)
              else
                7195+52*(s-185)
            else
              if s<189 then
                7299+52*(s-187)
              else
                7404+53*(s-189)
          else
            if s<196 then
              if s<194 then
                7563+54*(s-192)
              else
                7671+55*(s-194)
            else
              if s<198 then
                7782+56*(s-196)
              else
                7894+57*(s-198)
        else
          if s<210 then
            if s<205 then
              if s<203 then
                8065+57*(s-201)
              else
                8179+58*(s-203)
            else
              if s<207 then
                8294+57*(s-205)
              else
                if s<208 then
                  8408
                else
                  8465+58*(s-208)
          else
            if s<215 then
              if s<212 then
                8581+58*(s-210)
              else
                8697+59*(s-212)
            else
              if s<217 then
                8874+59*(s-215)
              else
                8993+60*(s-217)
    else
      if s<257 then
        if s<238 then
          if s<229 then
            if s<224 then
              9173+61*(s-220)
            else
              9417+62*(s-224)
          else
            if s<233 then
              9728+63*(s-229)
            else
              if s<235 then
                9981+64*(s-233)
              else
                if s<236 then
                  10109
                else
                  10173+65*(s-236)
        else
          if s<247 then
            if s<242 then
              if s<240 then
                10303+65*(s-238)
              else
                10433+66*(s-240)
            else
              if s<244 then
                10565+66*(s-242)
              else
                10697+67*(s-244)
          else
            if s<252 then
              if s<249 then
                10898+67*(s-247)
              else
                11033+68*(s-249)
            else
              11237+69*(s-252)
      else
        if s<275 then
          if s<266 then
            if s<261 then
              11583+70*(s-257)
            else
              if s<263 then
                11864+71*(s-261)
              else
                if s<264 then
                  12006
                else
                  12077+72*(s-264)
          else
            if s<270 then
              if s<268 then
                12221+72*(s-266)
              else
                12365+73*(s-268)
            else
              if s<272 then
                12511+73*(s-270)
              else
                12657+74*(s-272)
        else
          if s<284 then
            if s<279 then
              if s<277 then
                12879+74*(s-275)
              else
                13028+75*(s-277)
            else
              if s<281 then
                13178+75*(s-279)
              else
                13329+76*(s-281)
          else
            if s<289 then
              13557+77*(s-284)
            else
              if s<291 then
                13943+78*(s-289)
              else
                if s<292 then
                  14099
                else
                  14177+79*(s-292)

private def degrees (s : Nat) : Nat :=
  if s<147 then
    0
  else
    if s<220 then
      if s<183 then
        if s<165 then
          if s<156 then
            if s<151 then
              46
            else
              if s<153 then
                46
              else
                if s<154 then
                  45
                else
                  46
          else
            if s<160 then
              46
            else
              if s<162 then
                46+1*(s-160)
              else
                47
        else
          if s<174 then
            if s<169 then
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
        if s<201 then
          if s<192 then
            if s<187 then
              if s<185 then
                52
              else
                53
            else
              if s<189 then
                53
              else
                54
          else
            if s<196 then
              if s<194 then
                54+1*(s-192)
              else
                55+1*(s-194)
            else
              if s<198 then
                57
              else
                if s<199 then
                  57
                else
                  58
        else
          if s<210 then
            if s<205 then
              if s<203 then
                58
              else
                58+1*(s-203)
            else
              if s<207 then
                58
              else
                if s<208 then
                  58
                else
                  58+1*(s-208)
          else
            if s<215 then
              if s<212 then
                59
              else
                if s<213 then
                  59
                else
                  60
            else
              if s<217 then
                60
              else
                61
    else
      if s<257 then
        if s<238 then
          if s<229 then
            if s<224 then
              if s<222 then
                61+1*(s-220)
              else
                62
            else
              if s<226 then
                62+1*(s-224)
              else
                63
          else
            if s<233 then
              64
            else
              if s<235 then
                65
              else
                if s<236 then
                  65
                else
                  65+1*(s-236)
        else
          if s<247 then
            if s<242 then
              if s<240 then
                66
              else
                66+1*(s-240)
            else
              if s<244 then
                67
              else
                if s<245 then
                  67
                else
                  68
          else
            if s<252 then
              if s<249 then
                68
              else
                69
            else
              if s<254 then
                69+1*(s-252)
              else
                70
      else
        if s<275 then
          if s<266 then
            if s<261 then
              71
            else
              if s<263 then
                72
              else
                if s<264 then
                  72
                else
                  72+1*(s-264)
          else
            if s<270 then
              if s<268 then
                73
              else
                73+1*(s-268)
            else
              if s<272 then
                74
              else
                if s<273 then
                  74
                else
                  75
        else
          if s<284 then
            if s<279 then
              if s<277 then
                75
              else
                76
            else
              if s<281 then
                76
              else
                77
          else
            if s<289 then
              if s<286 then
                77+1*(s-284)
              else
                78
            else
              if s<291 then
                79
              else
                if s<292 then
                  79
                else
                  79+1*(s-292)

private def links (s : Nat) : Nat :=
  if s<147 then
    0
  else
    if s<220 then
      if s<183 then
        if s<165 then
          if s<156 then
            if s<151 then
              if s<149 then
                18+2*(s-147)
              else
                20
            else
              if s<153 then
                22
              else
                if s<154 then
                  26
                else
                  24+1*(s-154)
          else
            26
        else
          26
      else
        if s<201 then
          if s<192 then
            26
          else
            if s<196 then
              if s<194 then
                26
              else
                26-1*(s-194)
            else
              if s<198 then
                22
              else
                if s<199 then
                  24
                else
                  22
        else
          if s<210 then
            if s<205 then
              if s<203 then
                22+2*(s-201)
              else
                25-3*(s-203)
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
    FiniteBooleanRows.slice 294 8 (row 37 values degrees links thresholds widths) 0=true := by decide +kernel

private theorem slice_1 :
    FiniteBooleanRows.slice 294 8 (row 37 values degrees links thresholds widths) 1=true := by decide +kernel

private theorem slice_2 :
    FiniteBooleanRows.slice 294 8 (row 37 values degrees links thresholds widths) 2=true := by decide +kernel

private theorem slice_3 :
    FiniteBooleanRows.slice 294 8 (row 37 values degrees links thresholds widths) 3=true := by decide +kernel

private theorem slice_4 :
    FiniteBooleanRows.slice 294 8 (row 37 values degrees links thresholds widths) 4=true := by decide +kernel

private theorem slice_5 :
    FiniteBooleanRows.slice 294 8 (row 37 values degrees links thresholds widths) 5=true := by decide +kernel

private theorem slice_6 :
    FiniteBooleanRows.slice 294 8 (row 37 values degrees links thresholds widths) 6=true := by decide +kernel

private theorem slice_7 :
    FiniteBooleanRows.slice 294 8 (row 37 values degrees links thresholds widths) 7=true := by decide +kernel

private theorem slice_8 :
    FiniteBooleanRows.slice 294 8 (row 37 values degrees links thresholds widths) 8=true := by decide +kernel

private theorem slice_9 :
    FiniteBooleanRows.slice 294 8 (row 37 values degrees links thresholds widths) 9=true := by decide +kernel

private theorem slice_10 :
    FiniteBooleanRows.slice 294 8 (row 37 values degrees links thresholds widths) 10=true := by decide +kernel

private theorem slice_11 :
    FiniteBooleanRows.slice 294 8 (row 37 values degrees links thresholds widths) 11=true := by decide +kernel

private theorem slice_12 :
    FiniteBooleanRows.slice 294 8 (row 37 values degrees links thresholds widths) 12=true := by decide +kernel

private theorem slice_13 :
    FiniteBooleanRows.slice 294 8 (row 37 values degrees links thresholds widths) 13=true := by decide +kernel

private theorem slice_14 :
    FiniteBooleanRows.slice 294 8 (row 37 values degrees links thresholds widths) 14=true := by decide +kernel

private theorem slice_15 :
    FiniteBooleanRows.slice 294 8 (row 37 values degrees links thresholds widths) 15=true := by decide +kernel

private theorem slice_16 :
    FiniteBooleanRows.slice 294 8 (row 37 values degrees links thresholds widths) 16=true := by decide +kernel

private theorem slice_17 :
    FiniteBooleanRows.slice 294 8 (row 37 values degrees links thresholds widths) 17=true := by decide +kernel

private theorem slice_18 :
    FiniteBooleanRows.slice 294 8 (row 37 values degrees links thresholds widths) 18=true := by decide +kernel

private theorem slice_19 :
    FiniteBooleanRows.slice 294 8 (row 37 values degrees links thresholds widths) 19=true := by decide +kernel

private theorem slice_20 :
    FiniteBooleanRows.slice 294 8 (row 37 values degrees links thresholds widths) 20=true := by decide +kernel

private theorem slice_21 :
    FiniteBooleanRows.slice 294 8 (row 37 values degrees links thresholds widths) 21=true := by decide +kernel

private theorem slice_22 :
    FiniteBooleanRows.slice 294 8 (row 37 values degrees links thresholds widths) 22=true := by decide +kernel

private theorem slice_23 :
    FiniteBooleanRows.slice 294 8 (row 37 values degrees links thresholds widths) 23=true := by decide +kernel

private theorem slice_24 :
    FiniteBooleanRows.slice 294 8 (row 37 values degrees links thresholds widths) 24=true := by decide +kernel

private theorem slice_25 :
    FiniteBooleanRows.slice 294 8 (row 37 values degrees links thresholds widths) 25=true := by decide +kernel

private theorem slice_26 :
    FiniteBooleanRows.slice 294 8 (row 37 values degrees links thresholds widths) 26=true := by decide +kernel

private theorem slice_27 :
    FiniteBooleanRows.slice 294 8 (row 37 values degrees links thresholds widths) 27=true := by decide +kernel

private theorem slice_28 :
    FiniteBooleanRows.slice 294 8 (row 37 values degrees links thresholds widths) 28=true := by decide +kernel

private theorem slice_29 :
    FiniteBooleanRows.slice 294 8 (row 37 values degrees links thresholds widths) 29=true := by decide +kernel

private theorem slice_30 :
    FiniteBooleanRows.slice 294 8 (row 37 values degrees links thresholds widths) 30=true := by decide +kernel

private theorem slice_31 :
    FiniteBooleanRows.slice 294 8 (row 37 values degrees links thresholds widths) 31=true := by decide +kernel

private theorem slice_32 :
    FiniteBooleanRows.slice 294 8 (row 37 values degrees links thresholds widths) 32=true := by decide +kernel

private theorem slice_33 :
    FiniteBooleanRows.slice 294 8 (row 37 values degrees links thresholds widths) 33=true := by decide +kernel

private theorem slice_34 :
    FiniteBooleanRows.slice 294 8 (row 37 values degrees links thresholds widths) 34=true := by decide +kernel

private theorem slice_35 :
    FiniteBooleanRows.slice 294 8 (row 37 values degrees links thresholds widths) 35=true := by decide +kernel

private theorem slice_36 :
    FiniteBooleanRows.slice 294 8 (row 37 values degrees links thresholds widths) 36=true := by decide +kernel

private theorem rows : (List.range (order 37+1)).all (row 37 values degrees links thresholds widths)=true := by
  apply FiniteBooleanRows.of_slices (width := 8) (by decide)
  intro i within
  change i<37 at within
  have alternatives : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14
    ∨ i=15 ∨ i=16 ∨ i=17 ∨ i=18 ∨ i=19 ∨ i=20 ∨ i=21 ∨ i=22 ∨ i=23 ∨ i=24 ∨ i=25 ∨ i=26 ∨ i=27 ∨
    i=28 ∨ i=29 ∨ i=30 ∨ i=31 ∨ i=32 ∨ i=33 ∨ i=34 ∨ i=35 ∨ i=36 := by omega
  rcases alternatives with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

theorem profile : Nonempty (Schedule 37) :=
  from_rows 37 (by decide) values degrees links thresholds widths rows (by decide +kernel)

#print axioms profile

end Erdos556External.EvenAdaptiveProfileData37
