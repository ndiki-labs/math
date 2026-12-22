module
import all Erdos556External.Even47ProfileWitness
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini. Private profile certificate for the half-length 65. -/
namespace Erdos556External.Even47ProfileData65

open Erdos556External.Even47Numerics
open Erdos556External.Even47ProfileWitness
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def values (s : Nat) : Nat :=
  if s<259 then
    if s<129 then
      if s<64 then
        if s<32 then
          if s<16 then
            if s<8 then
              if s<4 then
                if s<2 then
                  0+0*(s-0)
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
                  91+14*(s-14)
          else
            if s<24 then
              if s<20 then
                if s<18 then
                  120+16*(s-16)
                else
                  153+18*(s-18)
              else
                if s<22 then
                  190+20*(s-20)
                else
                  231+22*(s-22)
            else
              if s<28 then
                if s<26 then
                  276+24*(s-24)
                else
                  325+26*(s-26)
              else
                if s<30 then
                  378+28*(s-28)
                else
                  435+30*(s-30)
        else
          if s<48 then
            if s<40 then
              if s<36 then
                if s<34 then
                  496+32*(s-32)
                else
                  561+34*(s-34)
              else
                if s<38 then
                  630+36*(s-36)
                else
                  703+38*(s-38)
            else
              if s<44 then
                if s<42 then
                  780+40*(s-40)
                else
                  861+42*(s-42)
              else
                if s<46 then
                  946+44*(s-44)
                else
                  1035+46*(s-46)
          else
            if s<56 then
              if s<52 then
                if s<50 then
                  1128+48*(s-48)
                else
                  1225+50*(s-50)
              else
                if s<54 then
                  1326+52*(s-52)
                else
                  1431+54*(s-54)
            else
              if s<60 then
                if s<58 then
                  1540+56*(s-56)
                else
                  1653+58*(s-58)
              else
                if s<62 then
                  1770+60*(s-60)
                else
                  1891+62*(s-62)
      else
        if s<96 then
          if s<80 then
            if s<72 then
              if s<68 then
                if s<66 then
                  2016+64*(s-64)
                else
                  2145+66*(s-66)
              else
                if s<70 then
                  2278+68*(s-68)
                else
                  2415+70*(s-70)
            else
              if s<76 then
                if s<74 then
                  2556+72*(s-72)
                else
                  2701+74*(s-74)
              else
                if s<78 then
                  2850+76*(s-76)
                else
                  3003+78*(s-78)
          else
            if s<88 then
              if s<84 then
                if s<82 then
                  3160+80*(s-80)
                else
                  3321+82*(s-82)
              else
                if s<86 then
                  3486+84*(s-84)
                else
                  3655+86*(s-86)
            else
              if s<92 then
                if s<90 then
                  3828+88*(s-88)
                else
                  4005+90*(s-90)
              else
                if s<94 then
                  4186+92*(s-92)
                else
                  4371+94*(s-94)
        else
          if s<112 then
            if s<104 then
              if s<100 then
                if s<98 then
                  4560+96*(s-96)
                else
                  4753+98*(s-98)
              else
                if s<102 then
                  4950+100*(s-100)
                else
                  5151+102*(s-102)
            else
              if s<108 then
                if s<106 then
                  5356+104*(s-104)
                else
                  5565+106*(s-106)
              else
                if s<110 then
                  5778+108*(s-108)
                else
                  5995+110*(s-110)
          else
            if s<120 then
              if s<116 then
                if s<114 then
                  6216+112*(s-112)
                else
                  6441+114*(s-114)
              else
                if s<118 then
                  6670+116*(s-116)
                else
                  6903+118*(s-118)
            else
              if s<124 then
                if s<122 then
                  7140+120*(s-120)
                else
                  7381+122*(s-122)
              else
                if s<126 then
                  7626+124*(s-124)
                else
                  if s<127 then
                    7875
                  else
                    8001+127*(s-127)
    else
      if s<194 then
        if s<161 then
          if s<145 then
            if s<137 then
              if s<133 then
                if s<131 then
                  8256+1*(s-129)
                else
                  8259+3*(s-131)
              else
                if s<135 then
                  8266+5*(s-133)
                else
                  8277+7*(s-135)
            else
              if s<141 then
                if s<139 then
                  8292+9*(s-137)
                else
                  8311+11*(s-139)
              else
                if s<143 then
                  8334+13*(s-141)
                else
                  8361+15*(s-143)
          else
            if s<153 then
              if s<149 then
                if s<147 then
                  8392+17*(s-145)
                else
                  8427+19*(s-147)
              else
                if s<151 then
                  8466+21*(s-149)
                else
                  8509+23*(s-151)
            else
              if s<157 then
                if s<155 then
                  8556+25*(s-153)
                else
                  8607+27*(s-155)
              else
                if s<159 then
                  8662+29*(s-157)
                else
                  8721+31*(s-159)
        else
          if s<177 then
            if s<169 then
              if s<165 then
                if s<163 then
                  8784+33*(s-161)
                else
                  8851+35*(s-163)
              else
                if s<167 then
                  8922+37*(s-165)
                else
                  8997+39*(s-167)
            else
              if s<173 then
                if s<171 then
                  9076+41*(s-169)
                else
                  9159+43*(s-171)
              else
                if s<175 then
                  9246+45*(s-173)
                else
                  9337+47*(s-175)
          else
            if s<185 then
              if s<181 then
                if s<179 then
                  9432+49*(s-177)
                else
                  9531+51*(s-179)
              else
                if s<183 then
                  9634+53*(s-181)
                else
                  9741+55*(s-183)
            else
              if s<189 then
                if s<187 then
                  9852+57*(s-185)
                else
                  9967+59*(s-187)
              else
                if s<191 then
                  10086+61*(s-189)
                else
                  if s<192 then
                    10209
                  else
                    10272+64*(s-192)
      else
        if s<226 then
          if s<210 then
            if s<202 then
              if s<198 then
                if s<196 then
                  10401+66*(s-194)
                else
                  10534+68*(s-196)
              else
                if s<200 then
                  10671+70*(s-198)
                else
                  10812+72*(s-200)
            else
              if s<206 then
                if s<204 then
                  10957+74*(s-202)
                else
                  11106+76*(s-204)
              else
                if s<208 then
                  11259+78*(s-206)
                else
                  11416+80*(s-208)
          else
            if s<218 then
              if s<214 then
                if s<212 then
                  11577+82*(s-210)
                else
                  11742+84*(s-212)
              else
                if s<216 then
                  11911+86*(s-214)
                else
                  12084+88*(s-216)
            else
              if s<222 then
                if s<220 then
                  12261+90*(s-218)
                else
                  12442+92*(s-220)
              else
                if s<224 then
                  12627+94*(s-222)
                else
                  12816+96*(s-224)
        else
          if s<242 then
            if s<234 then
              if s<230 then
                if s<228 then
                  13009+98*(s-226)
                else
                  13206+100*(s-228)
              else
                if s<232 then
                  13407+102*(s-230)
                else
                  13612+104*(s-232)
            else
              if s<238 then
                if s<236 then
                  13821+106*(s-234)
                else
                  14034+108*(s-236)
              else
                if s<240 then
                  14251+110*(s-238)
                else
                  14472+112*(s-240)
          else
            if s<250 then
              if s<246 then
                if s<244 then
                  14697+114*(s-242)
                else
                  14926+116*(s-244)
              else
                if s<248 then
                  15159+118*(s-246)
                else
                  15396+120*(s-248)
            else
              if s<254 then
                if s<252 then
                  15637+122*(s-250)
                else
                  15882+124*(s-252)
              else
                if s<256 then
                  16131+126*(s-254)
                else
                  if s<257 then
                    16384
                  else
                    16512+129*(s-257)
  else
    if s<388 then
      if s<323 then
        if s<291 then
          if s<275 then
            if s<267 then
              if s<263 then
                if s<261 then
                  16863+70*(s-259)
                else
                  17004+71*(s-261)
              else
                if s<265 then
                  17146+71*(s-263)
                else
                  17289+72*(s-265)
            else
              if s<271 then
                if s<269 then
                  17433+72*(s-267)
                else
                  17578+73*(s-269)
              else
                if s<273 then
                  17724+73*(s-271)
                else
                  17871+74*(s-273)
          else
            if s<283 then
              if s<279 then
                if s<277 then
                  18019+74*(s-275)
                else
                  18168+75*(s-277)
              else
                if s<281 then
                  18318+75*(s-279)
                else
                  18469+76*(s-281)
            else
              if s<287 then
                if s<285 then
                  18621+76*(s-283)
                else
                  18774+77*(s-285)
              else
                if s<289 then
                  18928+77*(s-287)
                else
                  19083+78*(s-289)
        else
          if s<307 then
            if s<299 then
              if s<295 then
                if s<293 then
                  19239+78*(s-291)
                else
                  19396+79*(s-293)
              else
                if s<297 then
                  19554+79*(s-295)
                else
                  19713+80*(s-297)
            else
              if s<303 then
                if s<301 then
                  19873+80*(s-299)
                else
                  20034+81*(s-301)
              else
                if s<305 then
                  20196+81*(s-303)
                else
                  20359+82*(s-305)
          else
            if s<315 then
              if s<311 then
                if s<309 then
                  20523+82*(s-307)
                else
                  20688+83*(s-309)
              else
                if s<313 then
                  20854+83*(s-311)
                else
                  21021+84*(s-313)
            else
              if s<319 then
                if s<317 then
                  21189+84*(s-315)
                else
                  21358+85*(s-317)
              else
                if s<321 then
                  21528+85*(s-319)
                else
                  21699+86*(s-321)
      else
        if s<355 then
          if s<339 then
            if s<331 then
              if s<327 then
                if s<325 then
                  21871+86*(s-323)
                else
                  22044+87*(s-325)
              else
                if s<329 then
                  22218+87*(s-327)
                else
                  22393+88*(s-329)
            else
              if s<335 then
                if s<333 then
                  22569+88*(s-331)
                else
                  22746+89*(s-333)
              else
                if s<337 then
                  22924+89*(s-335)
                else
                  23103+90*(s-337)
          else
            if s<347 then
              if s<343 then
                if s<341 then
                  23283+90*(s-339)
                else
                  23464+91*(s-341)
              else
                if s<345 then
                  23646+91*(s-343)
                else
                  23829+92*(s-345)
            else
              if s<351 then
                if s<349 then
                  24013+92*(s-347)
                else
                  24198+93*(s-349)
              else
                if s<353 then
                  24384+93*(s-351)
                else
                  24571+94*(s-353)
        else
          if s<371 then
            if s<363 then
              if s<359 then
                if s<357 then
                  24759+94*(s-355)
                else
                  24948+95*(s-357)
              else
                if s<361 then
                  25138+95*(s-359)
                else
                  25329+96*(s-361)
            else
              if s<367 then
                if s<365 then
                  25521+96*(s-363)
                else
                  25714+97*(s-365)
              else
                if s<369 then
                  25908+97*(s-367)
                else
                  26103+98*(s-369)
          else
            if s<379 then
              if s<375 then
                if s<373 then
                  26299+98*(s-371)
                else
                  26496+99*(s-373)
              else
                if s<377 then
                  26694+99*(s-375)
                else
                  26893+100*(s-377)
            else
              if s<383 then
                if s<381 then
                  27093+100*(s-379)
                else
                  27294+101*(s-381)
              else
                if s<385 then
                  27496+101*(s-383)
                else
                  27699+102*(s-385)
    else
      if s<453 then
        if s<420 then
          if s<404 then
            if s<396 then
              if s<392 then
                28005+103*(s-388)
              else
                28417+104*(s-392)
            else
              if s<400 then
                28833+105*(s-396)
              else
                29253+106*(s-400)
          else
            if s<412 then
              if s<408 then
                29677+107*(s-404)
              else
                30105+108*(s-408)
            else
              if s<416 then
                30537+109*(s-412)
              else
                30973+110*(s-416)
        else
          if s<436 then
            if s<428 then
              if s<424 then
                31413+111*(s-420)
              else
                31857+112*(s-424)
            else
              if s<432 then
                32305+113*(s-428)
              else
                32757+114*(s-432)
          else
            if s<444 then
              if s<440 then
                33213+115*(s-436)
              else
                33673+116*(s-440)
            else
              if s<448 then
                34137+117*(s-444)
              else
                34605+118*(s-448)
      else
        if s<485 then
          if s<469 then
            if s<461 then
              if s<457 then
                35196+119*(s-453)
              else
                35673+120*(s-457)
            else
              if s<465 then
                36154+121*(s-461)
              else
                36639+122*(s-465)
          else
            if s<477 then
              if s<473 then
                37128+123*(s-469)
              else
                37621+124*(s-473)
            else
              if s<481 then
                38118+125*(s-477)
              else
                38619+126*(s-481)
        else
          if s<501 then
            if s<493 then
              if s<489 then
                39124+127*(s-485)
              else
                39633+128*(s-489)
            else
              if s<497 then
                40146+129*(s-493)
              else
                40663+130*(s-497)
          else
            if s<509 then
              if s<505 then
                41184+131*(s-501)
              else
                41709+132*(s-505)
            else
              if s<513 then
                42239+142*(s-509)
              else
                if s<515 then
                  42807+143*(s-513)
                else
                  if s<516 then
                    43092
                  else
                    43235+144*(s-516)

private theorem slice_0 :
    FiniteBooleanRows.slice 518 32 (row 65 values) 0=true := by decide +kernel

private theorem slice_1 :
    FiniteBooleanRows.slice 518 32 (row 65 values) 1=true := by decide +kernel

private theorem slice_2 :
    FiniteBooleanRows.slice 518 32 (row 65 values) 2=true := by decide +kernel

private theorem slice_3 :
    FiniteBooleanRows.slice 518 32 (row 65 values) 3=true := by decide +kernel

private theorem slice_4 :
    FiniteBooleanRows.slice 518 32 (row 65 values) 4=true := by decide +kernel

private theorem slice_5 :
    FiniteBooleanRows.slice 518 32 (row 65 values) 5=true := by decide +kernel

private theorem slice_6 :
    FiniteBooleanRows.slice 518 32 (row 65 values) 6=true := by decide +kernel

private theorem slice_7 :
    FiniteBooleanRows.slice 518 32 (row 65 values) 7=true := by decide +kernel

private theorem slice_8 :
    FiniteBooleanRows.slice 518 32 (row 65 values) 8=true := by decide +kernel

private theorem slice_9 :
    FiniteBooleanRows.slice 518 32 (row 65 values) 9=true := by decide +kernel

private theorem slice_10 :
    FiniteBooleanRows.slice 518 32 (row 65 values) 10=true := by decide +kernel

private theorem slice_11 :
    FiniteBooleanRows.slice 518 32 (row 65 values) 11=true := by decide +kernel

private theorem slice_12 :
    FiniteBooleanRows.slice 518 32 (row 65 values) 12=true := by decide +kernel

private theorem slice_13 :
    FiniteBooleanRows.slice 518 32 (row 65 values) 13=true := by decide +kernel

private theorem slice_14 :
    FiniteBooleanRows.slice 518 32 (row 65 values) 14=true := by decide +kernel

private theorem slice_15 :
    FiniteBooleanRows.slice 518 32 (row 65 values) 15=true := by decide +kernel

private theorem slice_16 :
    FiniteBooleanRows.slice 518 32 (row 65 values) 16=true := by decide +kernel

private theorem rows : (List.range (order 65+1)).all (row 65 values)=true := by
  apply FiniteBooleanRows.of_slices (width := 32) (by decide)
  intro i within
  change i<17 at within
  have possible : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14
    ∨ i=15 ∨ i=16 := by omega
  rcases possible with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl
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

theorem profile : Nonempty (Profile 65) :=
  profile_from_rows 65 values rows (by decide +kernel)

#print axioms profile

end Erdos556External.Even47ProfileData65
