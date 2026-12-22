module
import all Erdos556External.EvenPaidNumerics
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini. Private paid profile certificate for the half-length 46. -/
namespace Erdos556External.EvenPaidProfileData46

open Erdos556External.Even47Numerics (order pairs)
open Erdos556External.EvenPaidNumerics
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def values (s : Nat) : Nat :=
  if s<183 then
    if s<91 then
      if s<45 then
        if s<22 then
          if s<11 then
            if s<5 then
              if s<2 then
                0+0*(s-0)
              else
                if s<3 then
                  1
                else
                  3+3*(s-3)
            else
              if s<8 then
                if s<6 then
                  10
                else
                  15+6*(s-6)
              else
                if s<9 then
                  28
                else
                  36+9*(s-9)
          else
            if s<16 then
              if s<13 then
                55+11*(s-11)
              else
                if s<14 then
                  78
                else
                  91+14*(s-14)
            else
              if s<19 then
                if s<17 then
                  120
                else
                  136+17*(s-17)
              else
                if s<20 then
                  171
                else
                  190+20*(s-20)
        else
          if s<33 then
            if s<27 then
              if s<24 then
                231+22*(s-22)
              else
                if s<25 then
                  276
                else
                  300+25*(s-25)
            else
              if s<30 then
                if s<28 then
                  351
                else
                  378+28*(s-28)
              else
                if s<31 then
                  435
                else
                  465+31*(s-31)
          else
            if s<39 then
              if s<36 then
                if s<34 then
                  528
                else
                  561+34*(s-34)
              else
                if s<37 then
                  630
                else
                  666+37*(s-37)
            else
              if s<42 then
                if s<40 then
                  741
                else
                  780+40*(s-40)
              else
                if s<43 then
                  861
                else
                  903+43*(s-43)
      else
        if s<68 then
          if s<56 then
            if s<50 then
              if s<47 then
                990+45*(s-45)
              else
                if s<48 then
                  1081
                else
                  1128+48*(s-48)
            else
              if s<53 then
                if s<51 then
                  1225
                else
                  1275+51*(s-51)
              else
                if s<54 then
                  1378
                else
                  1431+54*(s-54)
          else
            if s<62 then
              if s<59 then
                if s<57 then
                  1540
                else
                  1596+57*(s-57)
              else
                if s<60 then
                  1711
                else
                  1770+60*(s-60)
            else
              if s<65 then
                if s<63 then
                  1891
                else
                  1953+63*(s-63)
              else
                if s<66 then
                  2080
                else
                  2145+66*(s-66)
        else
          if s<79 then
            if s<73 then
              if s<70 then
                2278+68*(s-68)
              else
                if s<71 then
                  2415
                else
                  2485+71*(s-71)
            else
              if s<76 then
                if s<74 then
                  2628
                else
                  2701+74*(s-74)
              else
                if s<77 then
                  2850
                else
                  2926+77*(s-77)
          else
            if s<85 then
              if s<82 then
                if s<80 then
                  3081
                else
                  3160+80*(s-80)
              else
                if s<83 then
                  3321
                else
                  3403+83*(s-83)
            else
              if s<88 then
                if s<86 then
                  3570
                else
                  3655+86*(s-86)
              else
                if s<89 then
                  3828
                else
                  3916+89*(s-89)
    else
      if s<137 then
        if s<114 then
          if s<102 then
            if s<96 then
              if s<93 then
                4095+1*(s-91)
              else
                if s<94 then
                  4098
                else
                  4101+4*(s-94)
            else
              if s<99 then
                if s<97 then
                  4110
                else
                  4116+7*(s-97)
              else
                if s<100 then
                  4131
                else
                  4140+10*(s-100)
          else
            if s<108 then
              if s<105 then
                if s<103 then
                  4161
                else
                  4173+13*(s-103)
              else
                if s<106 then
                  4200
                else
                  4215+16*(s-106)
            else
              if s<111 then
                if s<109 then
                  4248
                else
                  4266+19*(s-109)
              else
                if s<112 then
                  4305
                else
                  4326+22*(s-112)
        else
          if s<125 then
            if s<119 then
              if s<116 then
                4371+24*(s-114)
              else
                if s<117 then
                  4420
                else
                  4446+27*(s-117)
            else
              if s<122 then
                if s<120 then
                  4501
                else
                  4530+30*(s-120)
              else
                if s<123 then
                  4591
                else
                  4623+33*(s-123)
          else
            if s<131 then
              if s<128 then
                if s<126 then
                  4690
                else
                  4725+36*(s-126)
              else
                if s<129 then
                  4798
                else
                  4836+39*(s-129)
            else
              if s<134 then
                if s<132 then
                  4915
                else
                  4956+42*(s-132)
              else
                if s<135 then
                  5041
                else
                  5085+45*(s-135)
      else
        if s<160 then
          if s<148 then
            if s<142 then
              if s<139 then
                5176+47*(s-137)
              else
                if s<140 then
                  5271
                else
                  5320+50*(s-140)
            else
              if s<145 then
                if s<143 then
                  5421
                else
                  5473+53*(s-143)
              else
                if s<146 then
                  5580
                else
                  5635+56*(s-146)
          else
            if s<154 then
              if s<151 then
                if s<149 then
                  5748
                else
                  5806+59*(s-149)
              else
                if s<152 then
                  5925
                else
                  5986+62*(s-152)
            else
              if s<157 then
                if s<155 then
                  6111
                else
                  6175+65*(s-155)
              else
                if s<158 then
                  6306
                else
                  6373+68*(s-158)
        else
          if s<171 then
            if s<165 then
              if s<162 then
                6510+70*(s-160)
              else
                if s<163 then
                  6651
                else
                  6723+73*(s-163)
            else
              if s<168 then
                if s<166 then
                  6870
                else
                  6945+76*(s-166)
              else
                if s<169 then
                  7098
                else
                  7176+79*(s-169)
          else
            if s<177 then
              if s<174 then
                if s<172 then
                  7335
                else
                  7416+82*(s-172)
              else
                if s<175 then
                  7581
                else
                  7665+85*(s-175)
            else
              if s<180 then
                if s<178 then
                  7836
                else
                  7923+88*(s-178)
              else
                if s<181 then
                  8100
                else
                  8190+91*(s-181)
  else
    if s<274 then
      if s<228 then
        if s<205 then
          if s<194 then
            if s<188 then
              if s<185 then
                8453+51*(s-183)
              else
                8556+52*(s-185)
            else
              if s<191 then
                8712+53*(s-188)
              else
                if s<192 then
                  8871
                else
                  8924+54*(s-192)
          else
            if s<199 then
              if s<196 then
                9032+54*(s-194)
              else
                9140+55*(s-196)
            else
              if s<202 then
                if s<200 then
                  9305
                else
                  9360+56*(s-200)
              else
                9472+56*(s-202)
        else
          if s<216 then
            if s<210 then
              if s<207 then
                9641+57*(s-205)
              else
                if s<208 then
                  9755
                else
                  9812+58*(s-208)
            else
              if s<213 then
                9928+58*(s-210)
              else
                10103+59*(s-213)
          else
            if s<222 then
              if s<219 then
                10280+60*(s-216)
              else
                if s<220 then
                  10460
                else
                  10520+61*(s-220)
            else
              if s<225 then
                10642+61*(s-222)
              else
                10826+62*(s-225)
      else
        if s<251 then
          if s<239 then
            if s<233 then
              11012+63*(s-228)
            else
              if s<236 then
                11328+64*(s-233)
              else
                11520+65*(s-236)
          else
            if s<245 then
              if s<242 then
                if s<240 then
                  11715
                else
                  11780+66*(s-240)
              else
                11912+66*(s-242)
            else
              if s<248 then
                12111+67*(s-245)
              else
                12312+68*(s-248)
        else
          if s<262 then
            if s<256 then
              if s<253 then
                12516+68*(s-251)
              else
                12653+69*(s-253)
            else
              if s<259 then
                12860+70*(s-256)
              else
                if s<260 then
                  13070
                else
                  13140+71*(s-260)
          else
            if s<268 then
              if s<265 then
                13282+71*(s-262)
              else
                13496+72*(s-265)
            else
              if s<271 then
                13712+73*(s-268)
              else
                if s<272 then
                  13931
                else
                  14004+74*(s-272)
    else
      if s<320 then
        if s<297 then
          if s<285 then
            if s<279 then
              if s<276 then
                14152+74*(s-274)
              else
                14300+75*(s-276)
            else
              if s<282 then
                if s<280 then
                  14525
                else
                  14600+76*(s-280)
              else
                14752+76*(s-282)
          else
            if s<291 then
              if s<288 then
                14981+77*(s-285)
              else
                15212+78*(s-288)
            else
              if s<294 then
                if s<292 then
                  15446
                else
                  15524+79*(s-292)
              else
                15682+79*(s-294)
        else
          if s<308 then
            if s<302 then
              if s<299 then
                15920+80*(s-297)
              else
                if s<300 then
                  16080
                else
                  16160+81*(s-300)
            else
              if s<305 then
                16322+81*(s-302)
              else
                16566+82*(s-305)
          else
            if s<314 then
              if s<311 then
                16812+83*(s-308)
              else
                if s<312 then
                  17061
                else
                  17144+84*(s-312)
            else
              if s<317 then
                17312+84*(s-314)
              else
                17565+85*(s-317)
      else
        if s<343 then
          if s<331 then
            if s<325 then
              17820+86*(s-320)
            else
              if s<328 then
                18251+87*(s-325)
              else
                18512+88*(s-328)
          else
            if s<337 then
              if s<334 then
                if s<332 then
                  18776
                else
                  18864+89*(s-332)
              else
                19042+89*(s-334)
            else
              if s<340 then
                19310+90*(s-337)
              else
                19580+91*(s-340)
        else
          if s<354 then
            if s<348 then
              if s<345 then
                19853+91*(s-343)
              else
                20036+92*(s-345)
            else
              if s<351 then
                20312+93*(s-348)
              else
                if s<352 then
                  20591
                else
                  20684+94*(s-352)
          else
            if s<360 then
              if s<357 then
                20872+94*(s-354)
              else
                21155+95*(s-357)
            else
              if s<363 then
                21440+96*(s-360)
              else
                if s<364 then
                  21728
                else
                  21824+97*(s-364)

private theorem slice_0 :
    FiniteBooleanRows.slice 366 8 (row 46 values) 0=true := by decide +kernel

private theorem slice_1 :
    FiniteBooleanRows.slice 366 8 (row 46 values) 1=true := by decide +kernel

private theorem slice_2 :
    FiniteBooleanRows.slice 366 8 (row 46 values) 2=true := by decide +kernel

private theorem slice_3 :
    FiniteBooleanRows.slice 366 8 (row 46 values) 3=true := by decide +kernel

private theorem slice_4 :
    FiniteBooleanRows.slice 366 8 (row 46 values) 4=true := by decide +kernel

private theorem slice_5 :
    FiniteBooleanRows.slice 366 8 (row 46 values) 5=true := by decide +kernel

private theorem slice_6 :
    FiniteBooleanRows.slice 366 8 (row 46 values) 6=true := by decide +kernel

private theorem slice_7 :
    FiniteBooleanRows.slice 366 8 (row 46 values) 7=true := by decide +kernel

private theorem slice_8 :
    FiniteBooleanRows.slice 366 8 (row 46 values) 8=true := by decide +kernel

private theorem slice_9 :
    FiniteBooleanRows.slice 366 8 (row 46 values) 9=true := by decide +kernel

private theorem slice_10 :
    FiniteBooleanRows.slice 366 8 (row 46 values) 10=true := by decide +kernel

private theorem slice_11 :
    FiniteBooleanRows.slice 366 8 (row 46 values) 11=true := by decide +kernel

private theorem slice_12 :
    FiniteBooleanRows.slice 366 8 (row 46 values) 12=true := by decide +kernel

private theorem slice_13 :
    FiniteBooleanRows.slice 366 8 (row 46 values) 13=true := by decide +kernel

private theorem slice_14 :
    FiniteBooleanRows.slice 366 8 (row 46 values) 14=true := by decide +kernel

private theorem slice_15 :
    FiniteBooleanRows.slice 366 8 (row 46 values) 15=true := by decide +kernel

private theorem slice_16 :
    FiniteBooleanRows.slice 366 8 (row 46 values) 16=true := by decide +kernel

private theorem slice_17 :
    FiniteBooleanRows.slice 366 8 (row 46 values) 17=true := by decide +kernel

private theorem slice_18 :
    FiniteBooleanRows.slice 366 8 (row 46 values) 18=true := by decide +kernel

private theorem slice_19 :
    FiniteBooleanRows.slice 366 8 (row 46 values) 19=true := by decide +kernel

private theorem slice_20 :
    FiniteBooleanRows.slice 366 8 (row 46 values) 20=true := by decide +kernel

private theorem slice_21 :
    FiniteBooleanRows.slice 366 8 (row 46 values) 21=true := by decide +kernel

private theorem slice_22 :
    FiniteBooleanRows.slice 366 8 (row 46 values) 22=true := by decide +kernel

private theorem slice_23 :
    FiniteBooleanRows.slice 366 8 (row 46 values) 23=true := by decide +kernel

private theorem slice_24 :
    FiniteBooleanRows.slice 366 8 (row 46 values) 24=true := by decide +kernel

private theorem slice_25 :
    FiniteBooleanRows.slice 366 8 (row 46 values) 25=true := by decide +kernel

private theorem slice_26 :
    FiniteBooleanRows.slice 366 8 (row 46 values) 26=true := by decide +kernel

private theorem slice_27 :
    FiniteBooleanRows.slice 366 8 (row 46 values) 27=true := by decide +kernel

private theorem slice_28 :
    FiniteBooleanRows.slice 366 8 (row 46 values) 28=true := by decide +kernel

private theorem slice_29 :
    FiniteBooleanRows.slice 366 8 (row 46 values) 29=true := by decide +kernel

private theorem slice_30 :
    FiniteBooleanRows.slice 366 8 (row 46 values) 30=true := by decide +kernel

private theorem slice_31 :
    FiniteBooleanRows.slice 366 8 (row 46 values) 31=true := by decide +kernel

private theorem slice_32 :
    FiniteBooleanRows.slice 366 8 (row 46 values) 32=true := by decide +kernel

private theorem slice_33 :
    FiniteBooleanRows.slice 366 8 (row 46 values) 33=true := by decide +kernel

private theorem slice_34 :
    FiniteBooleanRows.slice 366 8 (row 46 values) 34=true := by decide +kernel

private theorem slice_35 :
    FiniteBooleanRows.slice 366 8 (row 46 values) 35=true := by decide +kernel

private theorem slice_36 :
    FiniteBooleanRows.slice 366 8 (row 46 values) 36=true := by decide +kernel

private theorem slice_37 :
    FiniteBooleanRows.slice 366 8 (row 46 values) 37=true := by decide +kernel

private theorem slice_38 :
    FiniteBooleanRows.slice 366 8 (row 46 values) 38=true := by decide +kernel

private theorem slice_39 :
    FiniteBooleanRows.slice 366 8 (row 46 values) 39=true := by decide +kernel

private theorem slice_40 :
    FiniteBooleanRows.slice 366 8 (row 46 values) 40=true := by decide +kernel

private theorem slice_41 :
    FiniteBooleanRows.slice 366 8 (row 46 values) 41=true := by decide +kernel

private theorem slice_42 :
    FiniteBooleanRows.slice 366 8 (row 46 values) 42=true := by decide +kernel

private theorem slice_43 :
    FiniteBooleanRows.slice 366 8 (row 46 values) 43=true := by decide +kernel

private theorem slice_44 :
    FiniteBooleanRows.slice 366 8 (row 46 values) 44=true := by decide +kernel

private theorem slice_45 :
    FiniteBooleanRows.slice 366 8 (row 46 values) 45=true := by decide +kernel

private theorem rows : (List.range (order 46+1)).all (row 46 values)=true := by
  apply FiniteBooleanRows.of_slices (width := 8) (by decide)
  intro i within
  change i<46 at within
  have alternatives : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14
    ∨ i=15 ∨ i=16 ∨ i=17 ∨ i=18 ∨ i=19 ∨ i=20 ∨ i=21 ∨ i=22 ∨ i=23 ∨ i=24 ∨ i=25 ∨ i=26 ∨ i=27 ∨
    i=28 ∨ i=29 ∨ i=30 ∨ i=31 ∨ i=32 ∨ i=33 ∨ i=34 ∨ i=35 ∨ i=36 ∨ i=37 ∨ i=38 ∨ i=39 ∨ i=40 ∨
    i=41 ∨ i=42 ∨ i=43 ∨ i=44 ∨ i=45 := by omega
  rcases alternatives with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl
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
  · exact slice_40
  · exact slice_41
  · exact slice_42
  · exact slice_43
  · exact slice_44
  · exact slice_45

theorem profile : Nonempty (Profile 46) :=
  profile_from_rows 46 (by decide) values rows (by decide +kernel)

#print axioms profile

end Erdos556External.EvenPaidProfileData46
