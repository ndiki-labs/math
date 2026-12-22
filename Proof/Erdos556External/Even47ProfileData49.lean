module
import all Erdos556External.Even47ProfileWitness
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini. Private profile certificate for the half-length 49. -/
namespace Erdos556External.Even47ProfileData49

open Erdos556External.Even47Numerics
open Erdos556External.Even47ProfileWitness
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def values (s : Nat) : Nat :=
  if s<195 then
    if s<97 then
      if s<48 then
        if s<24 then
          if s<12 then
            if s<6 then
              if s<3 then
                if s<1 then
                  0
                else
                  0+1*(s-1)
              else
                if s<4 then
                  3
                else
                  6+4*(s-4)
            else
              if s<9 then
                if s<7 then
                  15
                else
                  21+7*(s-7)
              else
                if s<10 then
                  36
                else
                  45+10*(s-10)
          else
            if s<18 then
              if s<15 then
                if s<13 then
                  66
                else
                  78+13*(s-13)
              else
                if s<16 then
                  105
                else
                  120+16*(s-16)
            else
              if s<21 then
                if s<19 then
                  153
                else
                  171+19*(s-19)
              else
                if s<22 then
                  210
                else
                  231+22*(s-22)
        else
          if s<36 then
            if s<30 then
              if s<27 then
                if s<25 then
                  276
                else
                  300+25*(s-25)
              else
                if s<28 then
                  351
                else
                  378+28*(s-28)
            else
              if s<33 then
                if s<31 then
                  435
                else
                  465+31*(s-31)
              else
                if s<34 then
                  528
                else
                  561+34*(s-34)
          else
            if s<42 then
              if s<39 then
                if s<37 then
                  630
                else
                  666+37*(s-37)
              else
                if s<40 then
                  741
                else
                  780+40*(s-40)
            else
              if s<45 then
                if s<43 then
                  861
                else
                  903+43*(s-43)
              else
                if s<46 then
                  990
                else
                  1035+46*(s-46)
      else
        if s<72 then
          if s<60 then
            if s<54 then
              if s<51 then
                if s<49 then
                  1128
                else
                  1176+49*(s-49)
              else
                if s<52 then
                  1275
                else
                  1326+52*(s-52)
            else
              if s<57 then
                if s<55 then
                  1431
                else
                  1485+55*(s-55)
              else
                if s<58 then
                  1596
                else
                  1653+58*(s-58)
          else
            if s<66 then
              if s<63 then
                if s<61 then
                  1770
                else
                  1830+61*(s-61)
              else
                if s<64 then
                  1953
                else
                  2016+64*(s-64)
            else
              if s<69 then
                if s<67 then
                  2145
                else
                  2211+67*(s-67)
              else
                if s<70 then
                  2346
                else
                  2415+70*(s-70)
        else
          if s<84 then
            if s<78 then
              if s<75 then
                if s<73 then
                  2556
                else
                  2628+73*(s-73)
              else
                if s<76 then
                  2775
                else
                  2850+76*(s-76)
            else
              if s<81 then
                if s<79 then
                  3003
                else
                  3081+79*(s-79)
              else
                if s<82 then
                  3240
                else
                  3321+82*(s-82)
          else
            if s<90 then
              if s<87 then
                if s<85 then
                  3486
                else
                  3570+85*(s-85)
              else
                if s<88 then
                  3741
                else
                  3828+88*(s-88)
            else
              if s<93 then
                if s<91 then
                  4005
                else
                  4095+91*(s-91)
              else
                if s<95 then
                  4278+93*(s-93)
                else
                  4465+95*(s-95)
    else
      if s<146 then
        if s<121 then
          if s<109 then
            if s<103 then
              if s<100 then
                if s<98 then
                  4656
                else
                  4657+2*(s-98)
              else
                if s<101 then
                  4662
                else
                  4666+5*(s-101)
            else
              if s<106 then
                if s<104 then
                  4677
                else
                  4684+8*(s-104)
              else
                if s<107 then
                  4701
                else
                  4711+11*(s-107)
          else
            if s<115 then
              if s<112 then
                if s<110 then
                  4734
                else
                  4747+14*(s-110)
              else
                if s<113 then
                  4776
                else
                  4792+17*(s-113)
            else
              if s<118 then
                if s<116 then
                  4827
                else
                  4846+20*(s-116)
              else
                if s<119 then
                  4887
                else
                  4909+23*(s-119)
        else
          if s<133 then
            if s<127 then
              if s<124 then
                if s<122 then
                  4956
                else
                  4981+26*(s-122)
              else
                if s<125 then
                  5034
                else
                  5062+29*(s-125)
            else
              if s<130 then
                if s<128 then
                  5121
                else
                  5152+32*(s-128)
              else
                if s<131 then
                  5217
                else
                  5251+35*(s-131)
          else
            if s<139 then
              if s<136 then
                if s<134 then
                  5322
                else
                  5359+38*(s-134)
              else
                if s<137 then
                  5436
                else
                  5476+41*(s-137)
            else
              if s<142 then
                if s<140 then
                  5559
                else
                  5602+44*(s-140)
              else
                if s<144 then
                  5691+46*(s-142)
                else
                  5784+48*(s-144)
      else
        if s<170 then
          if s<158 then
            if s<152 then
              if s<149 then
                if s<147 then
                  5881
                else
                  5931+51*(s-147)
              else
                if s<150 then
                  6034
                else
                  6087+54*(s-150)
            else
              if s<155 then
                if s<153 then
                  6196
                else
                  6252+57*(s-153)
              else
                if s<156 then
                  6367
                else
                  6426+60*(s-156)
          else
            if s<164 then
              if s<161 then
                if s<159 then
                  6547
                else
                  6609+63*(s-159)
              else
                if s<162 then
                  6736
                else
                  6801+66*(s-162)
            else
              if s<167 then
                if s<165 then
                  6934
                else
                  7002+69*(s-165)
              else
                if s<168 then
                  7141
                else
                  7212+72*(s-168)
        else
          if s<182 then
            if s<176 then
              if s<173 then
                if s<171 then
                  7357
                else
                  7431+75*(s-171)
              else
                if s<174 then
                  7582
                else
                  7659+78*(s-174)
            else
              if s<179 then
                if s<177 then
                  7816
                else
                  7896+81*(s-177)
              else
                if s<180 then
                  8059
                else
                  8142+84*(s-180)
          else
            if s<188 then
              if s<185 then
                if s<183 then
                  8311
                else
                  8397+87*(s-183)
              else
                if s<186 then
                  8572
                else
                  8661+90*(s-186)
            else
              if s<191 then
                if s<189 then
                  8842
                else
                  8934+93*(s-189)
              else
                if s<193 then
                  9121+95*(s-191)
                else
                  9312+97*(s-193)
  else
    if s<292 then
      if s<243 then
        if s<219 then
          if s<207 then
            if s<201 then
              if s<198 then
                if s<196 then
                  9663
                else
                  9717+55*(s-196)
              else
                9827+55*(s-198)
            else
              if s<204 then
                9993+56*(s-201)
              else
                10161+57*(s-204)
          else
            if s<213 then
              if s<210 then
                if s<208 then
                  10332
                else
                  10389+58*(s-208)
              else
                10505+58*(s-210)
            else
              if s<216 then
                10680+59*(s-213)
              else
                10857+60*(s-216)
        else
          if s<231 then
            if s<225 then
              if s<222 then
                if s<220 then
                  11037
                else
                  11097+61*(s-220)
              else
                11219+61*(s-222)
            else
              if s<228 then
                11403+62*(s-225)
              else
                11589+63*(s-228)
          else
            if s<237 then
              if s<234 then
                if s<232 then
                  11778
                else
                  11841+64*(s-232)
              else
                11969+64*(s-234)
            else
              if s<240 then
                12162+65*(s-237)
              else
                12357+66*(s-240)
      else
        if s<267 then
          if s<255 then
            if s<249 then
              if s<246 then
                if s<244 then
                  12555
                else
                  12621+67*(s-244)
              else
                12755+67*(s-246)
            else
              if s<252 then
                12957+68*(s-249)
              else
                13161+69*(s-252)
          else
            if s<261 then
              if s<258 then
                if s<256 then
                  13368
                else
                  13437+70*(s-256)
              else
                13577+70*(s-258)
            else
              if s<264 then
                if s<262 then
                  13788
                else
                  13859+82*(s-262)
              else
                if s<265 then
                  14034
                else
                  14128+95*(s-265)
        else
          if s<279 then
            if s<273 then
              if s<270 then
                if s<268 then
                  14319
                else
                  14391+73*(s-268)
              else
                14537+73*(s-270)
            else
              if s<276 then
                14757+74*(s-273)
              else
                14979+75*(s-276)
          else
            if s<285 then
              if s<282 then
                if s<280 then
                  15204
                else
                  15279+76*(s-280)
              else
                15431+76*(s-282)
            else
              if s<288 then
                15660+77*(s-285)
              else
                15891+78*(s-288)
    else
      if s<341 then
        if s<316 then
          if s<304 then
            if s<298 then
              if s<295 then
                16203+79*(s-292)
              else
                if s<296 then
                  16440
                else
                  16519+80*(s-296)
            else
              if s<301 then
                16679+80*(s-298)
              else
                16920+81*(s-301)
          else
            if s<310 then
              if s<307 then
                17163+82*(s-304)
              else
                if s<308 then
                  17409
                else
                  17491+83*(s-308)
            else
              if s<313 then
                17657+83*(s-310)
              else
                17907+84*(s-313)
        else
          if s<328 then
            if s<322 then
              if s<319 then
                18159+85*(s-316)
              else
                if s<320 then
                  18414
                else
                  18499+86*(s-320)
            else
              if s<325 then
                18671+86*(s-322)
              else
                18930+87*(s-325)
          else
            if s<334 then
              if s<331 then
                19191+88*(s-328)
              else
                if s<332 then
                  19455
                else
                  19543+89*(s-332)
            else
              if s<337 then
                19721+89*(s-334)
              else
                19989+90*(s-337)
      else
        if s<365 then
          if s<353 then
            if s<347 then
              if s<344 then
                20350+91*(s-341)
              else
                20623+92*(s-344)
            else
              if s<350 then
                if s<348 then
                  20899
                else
                  20991+93*(s-348)
              else
                21177+93*(s-350)
          else
            if s<359 then
              if s<356 then
                21457+94*(s-353)
              else
                21739+95*(s-356)
            else
              if s<362 then
                if s<360 then
                  22024
                else
                  22119+96*(s-360)
              else
                22311+96*(s-362)
        else
          if s<377 then
            if s<371 then
              if s<368 then
                22600+97*(s-365)
              else
                22891+98*(s-368)
            else
              if s<374 then
                if s<372 then
                  23185
                else
                  23283+99*(s-372)
              else
                23481+99*(s-374)
          else
            if s<383 then
              if s<380 then
                23779+100*(s-377)
              else
                24079+101*(s-380)
            else
              if s<386 then
                if s<384 then
                  24382
                else
                  24483+102*(s-384)
              else
                if s<388 then
                  24687+102*(s-386)
                else
                  24891+103*(s-388)

private theorem slice_0 :
    FiniteBooleanRows.slice 390 32 (row 49 values) 0=true := by decide +kernel

private theorem slice_1 :
    FiniteBooleanRows.slice 390 32 (row 49 values) 1=true := by decide +kernel

private theorem slice_2 :
    FiniteBooleanRows.slice 390 32 (row 49 values) 2=true := by decide +kernel

private theorem slice_3 :
    FiniteBooleanRows.slice 390 32 (row 49 values) 3=true := by decide +kernel

private theorem slice_4 :
    FiniteBooleanRows.slice 390 32 (row 49 values) 4=true := by decide +kernel

private theorem slice_5 :
    FiniteBooleanRows.slice 390 32 (row 49 values) 5=true := by decide +kernel

private theorem slice_6 :
    FiniteBooleanRows.slice 390 32 (row 49 values) 6=true := by decide +kernel

private theorem slice_7 :
    FiniteBooleanRows.slice 390 32 (row 49 values) 7=true := by decide +kernel

private theorem slice_8 :
    FiniteBooleanRows.slice 390 32 (row 49 values) 8=true := by decide +kernel

private theorem slice_9 :
    FiniteBooleanRows.slice 390 32 (row 49 values) 9=true := by decide +kernel

private theorem slice_10 :
    FiniteBooleanRows.slice 390 32 (row 49 values) 10=true := by decide +kernel

private theorem slice_11 :
    FiniteBooleanRows.slice 390 32 (row 49 values) 11=true := by decide +kernel

private theorem slice_12 :
    FiniteBooleanRows.slice 390 32 (row 49 values) 12=true := by decide +kernel

private theorem rows : (List.range (order 49+1)).all (row 49 values)=true := by
  apply FiniteBooleanRows.of_slices (width := 32) (by decide)
  intro i within
  change i<13 at within
  have possible : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 := by omega
  rcases possible with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

theorem profile : Nonempty (Profile 49) :=
  profile_from_rows 49 values rows (by decide +kernel)

#print axioms profile

end Erdos556External.Even47ProfileData49
