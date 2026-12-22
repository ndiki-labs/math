module
import all Erdos556External.EvenAdaptiveProfileRows
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini. Private adaptive profile for the half-length 40. -/
namespace Erdos556External.EvenAdaptiveProfileData40

open Erdos556External.Even47Numerics (order pairs)
open Erdos556External.EvenAdaptiveProfileRows
open Erdos556External.EvenAdaptiveDetourNumbers (detour)
open Erdos556External.EvenDepartureSpan (Enough)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

private def values (s : Nat) : Nat :=
  if s<159 then
    if s<79 then
      if s<39 then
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
          if s<29 then
            if s<24 then
              if s<21 then
                171+19*(s-19)
              else
                if s<22 then
                  210
                else
                  231+22*(s-22)
            else
              if s<26 then
                276+24*(s-24)
              else
                if s<27 then
                  325
                else
                  351+27*(s-27)
          else
            if s<34 then
              if s<31 then
                406+29*(s-29)
              else
                if s<32 then
                  465
                else
                  496+32*(s-32)
            else
              if s<36 then
                561+34*(s-34)
              else
                if s<37 then
                  630
                else
                  666+37*(s-37)
      else
        if s<59 then
          if s<49 then
            if s<44 then
              if s<41 then
                741+39*(s-39)
              else
                if s<42 then
                  820
                else
                  861+42*(s-42)
            else
              if s<46 then
                946+44*(s-44)
              else
                if s<47 then
                  1035
                else
                  1081+47*(s-47)
          else
            if s<54 then
              if s<51 then
                1176+49*(s-49)
              else
                if s<52 then
                  1275
                else
                  1326+52*(s-52)
            else
              if s<56 then
                1431+54*(s-54)
              else
                if s<57 then
                  1540
                else
                  1596+57*(s-57)
        else
          if s<69 then
            if s<64 then
              if s<61 then
                1711+59*(s-59)
              else
                if s<62 then
                  1830
                else
                  1891+62*(s-62)
            else
              if s<66 then
                2016+64*(s-64)
              else
                if s<67 then
                  2145
                else
                  2211+67*(s-67)
          else
            if s<74 then
              if s<71 then
                2346+69*(s-69)
              else
                if s<72 then
                  2485
                else
                  2556+72*(s-72)
            else
              if s<76 then
                2701+74*(s-74)
              else
                if s<77 then
                  2850
                else
                  2926+77*(s-77)
    else
      if s<119 then
        if s<99 then
          if s<89 then
            if s<84 then
              if s<81 then
                3081+1*(s-79)
              else
                if s<82 then
                  3084
                else
                  3087+4*(s-82)
            else
              if s<86 then
                3096+6*(s-84)
              else
                if s<87 then
                  3109
                else
                  3117+9*(s-87)
          else
            if s<94 then
              if s<91 then
                3136+11*(s-89)
              else
                if s<92 then
                  3159
                else
                  3172+14*(s-92)
            else
              if s<96 then
                3201+16*(s-94)
              else
                if s<97 then
                  3234
                else
                  3252+19*(s-97)
        else
          if s<109 then
            if s<104 then
              if s<101 then
                3291+21*(s-99)
              else
                if s<102 then
                  3334
                else
                  3357+24*(s-102)
            else
              if s<106 then
                3406+26*(s-104)
              else
                if s<107 then
                  3459
                else
                  3487+29*(s-107)
          else
            if s<114 then
              if s<111 then
                3546+31*(s-109)
              else
                if s<112 then
                  3609
                else
                  3642+34*(s-112)
            else
              if s<116 then
                3711+36*(s-114)
              else
                if s<117 then
                  3784
                else
                  3822+39*(s-117)
      else
        if s<139 then
          if s<129 then
            if s<124 then
              if s<121 then
                3901+41*(s-119)
              else
                if s<122 then
                  3984
                else
                  4027+44*(s-122)
            else
              if s<126 then
                4116+46*(s-124)
              else
                if s<127 then
                  4209
                else
                  4257+49*(s-127)
          else
            if s<134 then
              if s<131 then
                4356+51*(s-129)
              else
                if s<132 then
                  4459
                else
                  4512+54*(s-132)
            else
              if s<136 then
                4621+56*(s-134)
              else
                if s<137 then
                  4734
                else
                  4792+59*(s-137)
        else
          if s<149 then
            if s<144 then
              if s<141 then
                4911+61*(s-139)
              else
                if s<142 then
                  5034
                else
                  5097+64*(s-142)
            else
              if s<146 then
                5226+66*(s-144)
              else
                if s<147 then
                  5359
                else
                  5427+69*(s-147)
          else
            if s<154 then
              if s<151 then
                5566+71*(s-149)
              else
                if s<152 then
                  5709
                else
                  5782+74*(s-152)
            else
              if s<156 then
                5931+76*(s-154)
              else
                if s<157 then
                  6084
                else
                  6162+79*(s-157)
  else
    if s<238 then
      if s<198 then
        if s<178 then
          if s<168 then
            if s<163 then
              if s<161 then
                6301+49*(s-159)
              else
                6399+48*(s-161)
            else
              if s<165 then
                6495+48*(s-163)
              else
                6590+47*(s-165)
          else
            if s<173 then
              6731+48*(s-168)
            else
              if s<175 then
                6972+49*(s-173)
              else
                if s<176 then
                  7070
                else
                  7119+50*(s-176)
        else
          if s<188 then
            if s<183 then
              if s<180 then
                7219+50*(s-178)
              else
                7319+51*(s-180)
            else
              if s<185 then
                7472+51*(s-183)
              else
                7575+52*(s-185)
          else
            if s<193 then
              7731+53*(s-188)
            else
              if s<195 then
                7997+54*(s-193)
              else
                if s<196 then
                  8105
                else
                  8159+55*(s-196)
      else
        if s<218 then
          if s<208 then
            if s<203 then
              if s<200 then
                8269+55*(s-198)
              else
                8379+56*(s-200)
            else
              if s<205 then
                8547+56*(s-203)
              else
                8660+57*(s-205)
          else
            if s<213 then
              8831+58*(s-208)
            else
              if s<215 then
                9122+61*(s-213)
              else
                if s<216 then
                  9244
                else
                  9305+62*(s-216)
        else
          if s<228 then
            if s<223 then
              if s<220 then
                9429+61*(s-218)
              else
                9550+61*(s-220)
            else
              if s<225 then
                9733+61*(s-223)
              else
                9856+62*(s-225)
          else
            if s<233 then
              10042+63*(s-228)
            else
              if s<235 then
                10358+64*(s-233)
              else
                if s<236 then
                  10486
                else
                  10550+65*(s-236)
    else
      if s<278 then
        if s<258 then
          if s<248 then
            if s<243 then
              if s<240 then
                10680+65*(s-238)
              else
                10810+66*(s-240)
            else
              if s<245 then
                11008+66*(s-243)
              else
                11141+67*(s-245)
          else
            if s<253 then
              11342+68*(s-248)
            else
              if s<255 then
                11683+69*(s-253)
              else
                if s<256 then
                  11821
                else
                  11890+70*(s-256)
        else
          if s<268 then
            if s<263 then
              if s<260 then
                12030+70*(s-258)
              else
                12170+71*(s-260)
            else
              if s<265 then
                12383+71*(s-263)
              else
                12526+72*(s-265)
          else
            if s<273 then
              12742+73*(s-268)
            else
              if s<275 then
                13108+74*(s-273)
              else
                if s<276 then
                  13256
                else
                  13330+75*(s-276)
      else
        if s<298 then
          if s<288 then
            if s<283 then
              if s<280 then
                13480+75*(s-278)
              else
                13630+76*(s-280)
            else
              if s<285 then
                13858+76*(s-283)
              else
                14011+77*(s-285)
          else
            if s<293 then
              14242+78*(s-288)
            else
              if s<295 then
                14633+79*(s-293)
              else
                if s<296 then
                  14791
                else
                  14870+80*(s-296)
        else
          if s<308 then
            if s<303 then
              if s<300 then
                15030+80*(s-298)
              else
                15190+81*(s-300)
            else
              if s<305 then
                15433+81*(s-303)
              else
                15596+82*(s-305)
          else
            if s<313 then
              15842+83*(s-308)
            else
              if s<315 then
                16258+84*(s-313)
              else
                if s<316 then
                  16426
                else
                  16510+85*(s-316)

private def degrees (s : Nat) : Nat :=
  if s<159 then
    0
  else
    if s<238 then
      if s<198 then
        if s<178 then
          if s<168 then
            if s<163 then
              if s<161 then
                50
              else
                49
            else
              if s<165 then
                49
              else
                48
          else
            if s<173 then
              if s<170 then
                48+1*(s-168)
              else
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
          if s<188 then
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
            if s<193 then
              if s<190 then
                53+1*(s-188)
              else
                54
            else
              if s<195 then
                55
              else
                if s<196 then
                  55
                else
                  55+1*(s-196)
      else
        if s<218 then
          if s<208 then
            if s<203 then
              if s<200 then
                56
              else
                if s<201 then
                  56
                else
                  57
            else
              if s<205 then
                57
              else
                58
          else
            if s<213 then
              if s<210 then
                58+1*(s-208)
              else
                59
            else
              if s<215 then
                60
              else
                if s<216 then
                  62
                else
                  62+1*(s-216)
        else
          if s<228 then
            if s<223 then
              if s<220 then
                63-2*(s-218)
              else
                if s<221 then
                  61
                else
                  62
            else
              if s<225 then
                62
              else
                63
          else
            if s<233 then
              if s<230 then
                63+1*(s-228)
              else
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
      if s<278 then
        if s<258 then
          if s<248 then
            if s<243 then
              if s<240 then
                66
              else
                if s<241 then
                  66
                else
                  67
            else
              if s<245 then
                67
              else
                68
          else
            if s<253 then
              if s<250 then
                68+1*(s-248)
              else
                69
            else
              if s<255 then
                70
              else
                if s<256 then
                  70
                else
                  70+1*(s-256)
        else
          if s<268 then
            if s<263 then
              if s<260 then
                71
              else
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
            if s<273 then
              if s<270 then
                73+1*(s-268)
              else
                74
            else
              if s<275 then
                75
              else
                if s<276 then
                  75
                else
                  75+1*(s-276)
      else
        if s<298 then
          if s<288 then
            if s<283 then
              if s<280 then
                76
              else
                if s<281 then
                  76
                else
                  77
            else
              if s<285 then
                77
              else
                78
          else
            if s<293 then
              if s<290 then
                78+1*(s-288)
              else
                79
            else
              if s<295 then
                80
              else
                if s<296 then
                  80
                else
                  80+1*(s-296)
        else
          if s<308 then
            if s<303 then
              if s<300 then
                81
              else
                if s<301 then
                  81
                else
                  82
            else
              if s<305 then
                82
              else
                83
          else
            if s<313 then
              if s<310 then
                83+1*(s-308)
              else
                84
            else
              if s<315 then
                85
              else
                if s<316 then
                  85
                else
                  85+1*(s-316)

private def links (s : Nat) : Nat :=
  if s<159 then
    0
  else
    if s<238 then
      if s<198 then
        if s<178 then
          if s<168 then
            if s<163 then
              if s<161 then
                18
              else
                22
            else
              if s<165 then
                24+1*(s-163)
              else
                26
          else
            26
        else
          26
      else
        if s<218 then
          if s<208 then
            26
          else
            if s<213 then
              26
            else
              if s<215 then
                26
              else
                if s<216 then
                  24
                else
                  25-3*(s-216)
        else
          if s<228 then
            if s<223 then
              if s<220 then
                22+4*(s-218)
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
    FiniteBooleanRows.slice 318 8 (row 40 values degrees links thresholds widths) 0=true := by decide +kernel

private theorem slice_1 :
    FiniteBooleanRows.slice 318 8 (row 40 values degrees links thresholds widths) 1=true := by decide +kernel

private theorem slice_2 :
    FiniteBooleanRows.slice 318 8 (row 40 values degrees links thresholds widths) 2=true := by decide +kernel

private theorem slice_3 :
    FiniteBooleanRows.slice 318 8 (row 40 values degrees links thresholds widths) 3=true := by decide +kernel

private theorem slice_4 :
    FiniteBooleanRows.slice 318 8 (row 40 values degrees links thresholds widths) 4=true := by decide +kernel

private theorem slice_5 :
    FiniteBooleanRows.slice 318 8 (row 40 values degrees links thresholds widths) 5=true := by decide +kernel

private theorem slice_6 :
    FiniteBooleanRows.slice 318 8 (row 40 values degrees links thresholds widths) 6=true := by decide +kernel

private theorem slice_7 :
    FiniteBooleanRows.slice 318 8 (row 40 values degrees links thresholds widths) 7=true := by decide +kernel

private theorem slice_8 :
    FiniteBooleanRows.slice 318 8 (row 40 values degrees links thresholds widths) 8=true := by decide +kernel

private theorem slice_9 :
    FiniteBooleanRows.slice 318 8 (row 40 values degrees links thresholds widths) 9=true := by decide +kernel

private theorem slice_10 :
    FiniteBooleanRows.slice 318 8 (row 40 values degrees links thresholds widths) 10=true := by decide +kernel

private theorem slice_11 :
    FiniteBooleanRows.slice 318 8 (row 40 values degrees links thresholds widths) 11=true := by decide +kernel

private theorem slice_12 :
    FiniteBooleanRows.slice 318 8 (row 40 values degrees links thresholds widths) 12=true := by decide +kernel

private theorem slice_13 :
    FiniteBooleanRows.slice 318 8 (row 40 values degrees links thresholds widths) 13=true := by decide +kernel

private theorem slice_14 :
    FiniteBooleanRows.slice 318 8 (row 40 values degrees links thresholds widths) 14=true := by decide +kernel

private theorem slice_15 :
    FiniteBooleanRows.slice 318 8 (row 40 values degrees links thresholds widths) 15=true := by decide +kernel

private theorem slice_16 :
    FiniteBooleanRows.slice 318 8 (row 40 values degrees links thresholds widths) 16=true := by decide +kernel

private theorem slice_17 :
    FiniteBooleanRows.slice 318 8 (row 40 values degrees links thresholds widths) 17=true := by decide +kernel

private theorem slice_18 :
    FiniteBooleanRows.slice 318 8 (row 40 values degrees links thresholds widths) 18=true := by decide +kernel

private theorem slice_19 :
    FiniteBooleanRows.slice 318 8 (row 40 values degrees links thresholds widths) 19=true := by decide +kernel

private theorem slice_20 :
    FiniteBooleanRows.slice 318 8 (row 40 values degrees links thresholds widths) 20=true := by decide +kernel

private theorem slice_21 :
    FiniteBooleanRows.slice 318 8 (row 40 values degrees links thresholds widths) 21=true := by decide +kernel

private theorem slice_22 :
    FiniteBooleanRows.slice 318 8 (row 40 values degrees links thresholds widths) 22=true := by decide +kernel

private theorem slice_23 :
    FiniteBooleanRows.slice 318 8 (row 40 values degrees links thresholds widths) 23=true := by decide +kernel

private theorem slice_24 :
    FiniteBooleanRows.slice 318 8 (row 40 values degrees links thresholds widths) 24=true := by decide +kernel

private theorem slice_25 :
    FiniteBooleanRows.slice 318 8 (row 40 values degrees links thresholds widths) 25=true := by decide +kernel

private theorem slice_26 :
    FiniteBooleanRows.slice 318 8 (row 40 values degrees links thresholds widths) 26=true := by decide +kernel

private theorem slice_27 :
    FiniteBooleanRows.slice 318 8 (row 40 values degrees links thresholds widths) 27=true := by decide +kernel

private theorem slice_28 :
    FiniteBooleanRows.slice 318 8 (row 40 values degrees links thresholds widths) 28=true := by decide +kernel

private theorem slice_29 :
    FiniteBooleanRows.slice 318 8 (row 40 values degrees links thresholds widths) 29=true := by decide +kernel

private theorem slice_30 :
    FiniteBooleanRows.slice 318 8 (row 40 values degrees links thresholds widths) 30=true := by decide +kernel

private theorem slice_31 :
    FiniteBooleanRows.slice 318 8 (row 40 values degrees links thresholds widths) 31=true := by decide +kernel

private theorem slice_32 :
    FiniteBooleanRows.slice 318 8 (row 40 values degrees links thresholds widths) 32=true := by decide +kernel

private theorem slice_33 :
    FiniteBooleanRows.slice 318 8 (row 40 values degrees links thresholds widths) 33=true := by decide +kernel

private theorem slice_34 :
    FiniteBooleanRows.slice 318 8 (row 40 values degrees links thresholds widths) 34=true := by decide +kernel

private theorem slice_35 :
    FiniteBooleanRows.slice 318 8 (row 40 values degrees links thresholds widths) 35=true := by decide +kernel

private theorem slice_36 :
    FiniteBooleanRows.slice 318 8 (row 40 values degrees links thresholds widths) 36=true := by decide +kernel

private theorem slice_37 :
    FiniteBooleanRows.slice 318 8 (row 40 values degrees links thresholds widths) 37=true := by decide +kernel

private theorem slice_38 :
    FiniteBooleanRows.slice 318 8 (row 40 values degrees links thresholds widths) 38=true := by decide +kernel

private theorem slice_39 :
    FiniteBooleanRows.slice 318 8 (row 40 values degrees links thresholds widths) 39=true := by decide +kernel

private theorem rows : (List.range (order 40+1)).all (row 40 values degrees links thresholds widths)=true := by
  apply FiniteBooleanRows.of_slices (width := 8) (by decide)
  intro i within
  change i<40 at within
  have alternatives : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14
    ∨ i=15 ∨ i=16 ∨ i=17 ∨ i=18 ∨ i=19 ∨ i=20 ∨ i=21 ∨ i=22 ∨ i=23 ∨ i=24 ∨ i=25 ∨ i=26 ∨ i=27 ∨
    i=28 ∨ i=29 ∨ i=30 ∨ i=31 ∨ i=32 ∨ i=33 ∨ i=34 ∨ i=35 ∨ i=36 ∨ i=37 ∨ i=38 ∨ i=39 := by omega
  rcases alternatives with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact slice_39

theorem profile : Nonempty (Schedule 40) :=
  from_rows 40 (by decide) values degrees links thresholds widths rows (by decide +kernel)

#print axioms profile

end Erdos556External.EvenAdaptiveProfileData40
