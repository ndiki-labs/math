module
import all Erdos556External.Even47ProfileWitness
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini. Private profile certificate for the half-length 52. -/
namespace Erdos556External.Even47ProfileData52

open Erdos556External.Even47Numerics
open Erdos556External.Even47ProfileWitness
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def values (s : Nat) : Nat :=
  if s<207 then
    if s<103 then
      if s<51 then
        if s<25 then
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
                if s<23 then
                  210+21*(s-21)
                else
                  253+23*(s-23)
        else
          if s<38 then
            if s<31 then
              if s<28 then
                if s<26 then
                  300
                else
                  325+26*(s-26)
              else
                if s<29 then
                  378
                else
                  406+29*(s-29)
            else
              if s<34 then
                if s<32 then
                  465
                else
                  496+32*(s-32)
              else
                if s<36 then
                  561+34*(s-34)
                else
                  630+36*(s-36)
          else
            if s<44 then
              if s<41 then
                if s<39 then
                  703
                else
                  741+39*(s-39)
              else
                if s<42 then
                  820
                else
                  861+42*(s-42)
            else
              if s<47 then
                if s<45 then
                  946
                else
                  990+45*(s-45)
              else
                if s<49 then
                  1081+47*(s-47)
                else
                  1176+49*(s-49)
      else
        if s<77 then
          if s<64 then
            if s<57 then
              if s<54 then
                if s<52 then
                  1275
                else
                  1326+52*(s-52)
              else
                if s<55 then
                  1431
                else
                  1485+55*(s-55)
            else
              if s<60 then
                if s<58 then
                  1596
                else
                  1653+58*(s-58)
              else
                if s<62 then
                  1770+60*(s-60)
                else
                  1891+62*(s-62)
          else
            if s<70 then
              if s<67 then
                if s<65 then
                  2016
                else
                  2080+65*(s-65)
              else
                if s<68 then
                  2211
                else
                  2278+68*(s-68)
            else
              if s<73 then
                if s<71 then
                  2415
                else
                  2485+71*(s-71)
              else
                if s<75 then
                  2628+73*(s-73)
                else
                  2775+75*(s-75)
        else
          if s<90 then
            if s<83 then
              if s<80 then
                if s<78 then
                  2926
                else
                  3003+78*(s-78)
              else
                if s<81 then
                  3160
                else
                  3240+81*(s-81)
            else
              if s<86 then
                if s<84 then
                  3403
                else
                  3486+84*(s-84)
              else
                if s<88 then
                  3655+86*(s-86)
                else
                  3828+88*(s-88)
          else
            if s<96 then
              if s<93 then
                if s<91 then
                  4005
                else
                  4095+91*(s-91)
              else
                if s<94 then
                  4278
                else
                  4371+94*(s-94)
            else
              if s<99 then
                if s<97 then
                  4560
                else
                  4656+97*(s-97)
              else
                if s<101 then
                  4851+99*(s-99)
                else
                  5050+101*(s-101)
    else
      if s<155 then
        if s<129 then
          if s<116 then
            if s<109 then
              if s<106 then
                if s<104 then
                  5253
                else
                  5254+2*(s-104)
              else
                if s<107 then
                  5259
                else
                  5263+5*(s-107)
            else
              if s<112 then
                if s<110 then
                  5274
                else
                  5281+8*(s-110)
              else
                if s<114 then
                  5298+10*(s-112)
                else
                  5319+12*(s-114)
          else
            if s<122 then
              if s<119 then
                if s<117 then
                  5344
                else
                  5358+15*(s-117)
              else
                if s<120 then
                  5389
                else
                  5406+18*(s-120)
            else
              if s<125 then
                if s<123 then
                  5443
                else
                  5463+21*(s-123)
              else
                if s<127 then
                  5506+23*(s-125)
                else
                  5553+25*(s-127)
        else
          if s<142 then
            if s<135 then
              if s<132 then
                if s<130 then
                  5604
                else
                  5631+28*(s-130)
              else
                if s<133 then
                  5688
                else
                  5718+31*(s-133)
            else
              if s<138 then
                if s<136 then
                  5781
                else
                  5814+34*(s-136)
              else
                if s<140 then
                  5883+36*(s-138)
                else
                  5956+38*(s-140)
          else
            if s<148 then
              if s<145 then
                if s<143 then
                  6033
                else
                  6073+41*(s-143)
              else
                if s<146 then
                  6156
                else
                  6199+44*(s-146)
            else
              if s<151 then
                if s<149 then
                  6288
                else
                  6334+47*(s-149)
              else
                if s<153 then
                  6429+49*(s-151)
                else
                  6528+51*(s-153)
      else
        if s<181 then
          if s<168 then
            if s<161 then
              if s<158 then
                if s<156 then
                  6631
                else
                  6684+54*(s-156)
              else
                if s<159 then
                  6793
                else
                  6849+57*(s-159)
            else
              if s<164 then
                if s<162 then
                  6964
                else
                  7023+60*(s-162)
              else
                if s<166 then
                  7144+62*(s-164)
                else
                  7269+64*(s-166)
          else
            if s<174 then
              if s<171 then
                if s<169 then
                  7398
                else
                  7464+67*(s-169)
              else
                if s<172 then
                  7599
                else
                  7668+70*(s-172)
            else
              if s<177 then
                if s<175 then
                  7809
                else
                  7881+73*(s-175)
              else
                if s<179 then
                  8028+75*(s-177)
                else
                  8179+77*(s-179)
        else
          if s<194 then
            if s<187 then
              if s<184 then
                if s<182 then
                  8334
                else
                  8413+80*(s-182)
              else
                if s<185 then
                  8574
                else
                  8656+83*(s-185)
            else
              if s<190 then
                if s<188 then
                  8823
                else
                  8908+86*(s-188)
              else
                if s<192 then
                  9081+88*(s-190)
                else
                  9258+90*(s-192)
          else
            if s<200 then
              if s<197 then
                if s<195 then
                  9439
                else
                  9531+93*(s-195)
              else
                if s<198 then
                  9718
                else
                  9813+96*(s-198)
            else
              if s<203 then
                if s<201 then
                  10006
                else
                  10104+99*(s-201)
              else
                if s<205 then
                  10303+101*(s-203)
                else
                  10506+103*(s-205)
  else
    if s<310 then
      if s<258 then
        if s<232 then
          if s<219 then
            if s<213 then
              if s<210 then
                if s<208 then
                  10857
                else
                  10914+58*(s-208)
              else
                11030+58*(s-210)
            else
              if s<216 then
                11205+59*(s-213)
              else
                11382+60*(s-216)
          else
            if s<225 then
              if s<222 then
                if s<220 then
                  11562
                else
                  11622+61*(s-220)
              else
                11744+61*(s-222)
            else
              if s<228 then
                11928+62*(s-225)
              else
                12114+63*(s-228)
        else
          if s<245 then
            if s<238 then
              if s<235 then
                12366+64*(s-232)
              else
                if s<236 then
                  12558
                else
                  12622+65*(s-236)
            else
              if s<241 then
                12752+65*(s-238)
              else
                12948+66*(s-241)
          else
            if s<251 then
              if s<248 then
                13213+67*(s-245)
              else
                13414+68*(s-248)
            else
              if s<254 then
                if s<252 then
                  13618
                else
                  13686+69*(s-252)
              else
                if s<256 then
                  13824+69*(s-254)
                else
                  13962+70*(s-256)
      else
        if s<284 then
          if s<271 then
            if s<264 then
              if s<261 then
                14102+70*(s-258)
              else
                14313+71*(s-261)
            else
              if s<267 then
                14526+72*(s-264)
              else
                if s<269 then
                  14742+72*(s-267)
                else
                  14887+73*(s-269)
          else
            if s<277 then
              if s<274 then
                if s<272 then
                  15033
                else
                  15106+74*(s-272)
              else
                15254+74*(s-274)
            else
              if s<280 then
                15477+75*(s-277)
              else
                15702+76*(s-280)
        else
          if s<297 then
            if s<290 then
              if s<287 then
                if s<285 then
                  16008
                else
                  16110+77*(s-285)
              else
                if s<288 then
                  16264
                else
                  16341+78*(s-288)
            else
              if s<293 then
                16497+78*(s-290)
              else
                16732+79*(s-293)
          else
            if s<303 then
              if s<300 then
                17049+80*(s-297)
              else
                17289+81*(s-300)
            else
              if s<306 then
                if s<304 then
                  17532
                else
                  17613+82*(s-304)
              else
                if s<308 then
                  17777+82*(s-306)
                else
                  17941+83*(s-308)
    else
      if s<362 then
        if s<336 then
          if s<323 then
            if s<316 then
              if s<313 then
                18107+83*(s-310)
              else
                18357+84*(s-313)
            else
              if s<319 then
                18609+85*(s-316)
              else
                if s<321 then
                  18864+85*(s-319)
                else
                  19035+86*(s-321)
          else
            if s<329 then
              if s<326 then
                if s<324 then
                  19207
                else
                  19293+87*(s-324)
              else
                19467+87*(s-326)
            else
              if s<332 then
                19729+88*(s-329)
              else
                19993+89*(s-332)
        else
          if s<349 then
            if s<342 then
              if s<339 then
                20349+90*(s-336)
              else
                if s<340 then
                  20619
                else
                  20709+91*(s-340)
            else
              if s<345 then
                20891+91*(s-342)
              else
                21165+92*(s-345)
          else
            if s<355 then
              if s<352 then
                21534+93*(s-349)
              else
                21813+94*(s-352)
            else
              if s<358 then
                if s<356 then
                  22095
                else
                  22189+95*(s-356)
              else
                if s<360 then
                  22379+95*(s-358)
                else
                  22569+96*(s-360)
      else
        if s<388 then
          if s<375 then
            if s<368 then
              if s<365 then
                22761+96*(s-362)
              else
                23050+97*(s-365)
            else
              if s<371 then
                23341+98*(s-368)
              else
                if s<373 then
                  23635+98*(s-371)
                else
                  23832+99*(s-373)
          else
            if s<381 then
              if s<378 then
                if s<376 then
                  24030
                else
                  24129+100*(s-376)
              else
                24329+100*(s-378)
            else
              if s<384 then
                24630+101*(s-381)
              else
                24933+102*(s-384)
        else
          if s<401 then
            if s<394 then
              if s<391 then
                25341+103*(s-388)
              else
                if s<392 then
                  25650
                else
                  25753+104*(s-392)
            else
              if s<397 then
                25961+104*(s-394)
              else
                26274+105*(s-397)
          else
            if s<407 then
              if s<404 then
                26695+106*(s-401)
              else
                27013+107*(s-404)
            else
              if s<410 then
                if s<408 then
                  27334
                else
                  27441+108*(s-408)
              else
                if s<412 then
                  27657+108*(s-410)
                else
                  27873+109*(s-412)

private theorem slice_0 :
    FiniteBooleanRows.slice 414 32 (row 52 values) 0=true := by decide +kernel

private theorem slice_1 :
    FiniteBooleanRows.slice 414 32 (row 52 values) 1=true := by decide +kernel

private theorem slice_2 :
    FiniteBooleanRows.slice 414 32 (row 52 values) 2=true := by decide +kernel

private theorem slice_3 :
    FiniteBooleanRows.slice 414 32 (row 52 values) 3=true := by decide +kernel

private theorem slice_4 :
    FiniteBooleanRows.slice 414 32 (row 52 values) 4=true := by decide +kernel

private theorem slice_5 :
    FiniteBooleanRows.slice 414 32 (row 52 values) 5=true := by decide +kernel

private theorem slice_6 :
    FiniteBooleanRows.slice 414 32 (row 52 values) 6=true := by decide +kernel

private theorem slice_7 :
    FiniteBooleanRows.slice 414 32 (row 52 values) 7=true := by decide +kernel

private theorem slice_8 :
    FiniteBooleanRows.slice 414 32 (row 52 values) 8=true := by decide +kernel

private theorem slice_9 :
    FiniteBooleanRows.slice 414 32 (row 52 values) 9=true := by decide +kernel

private theorem slice_10 :
    FiniteBooleanRows.slice 414 32 (row 52 values) 10=true := by decide +kernel

private theorem slice_11 :
    FiniteBooleanRows.slice 414 32 (row 52 values) 11=true := by decide +kernel

private theorem slice_12 :
    FiniteBooleanRows.slice 414 32 (row 52 values) 12=true := by decide +kernel

private theorem rows : (List.range (order 52+1)).all (row 52 values)=true := by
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

theorem profile : Nonempty (Profile 52) :=
  profile_from_rows 52 values rows (by decide +kernel)

#print axioms profile

end Erdos556External.Even47ProfileData52
