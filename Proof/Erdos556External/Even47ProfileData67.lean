module
import all Erdos556External.Even47ProfileWitness
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini. Private profile certificate for the half-length 67. -/
namespace Erdos556External.Even47ProfileData67

open Erdos556External.Even47Numerics
open Erdos556External.Even47ProfileWitness
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def values (s : Nat) : Nat :=
  if s<267 then
    if s<133 then
      if s<66 then
        if s<33 then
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
                  if s<31 then
                    435
                  else
                    465+31*(s-31)
        else
          if s<49 then
            if s<41 then
              if s<37 then
                if s<35 then
                  528+33*(s-33)
                else
                  595+35*(s-35)
              else
                if s<39 then
                  666+37*(s-37)
                else
                  741+39*(s-39)
            else
              if s<45 then
                if s<43 then
                  820+41*(s-41)
                else
                  903+43*(s-43)
              else
                if s<47 then
                  990+45*(s-45)
                else
                  1081+47*(s-47)
          else
            if s<57 then
              if s<53 then
                if s<51 then
                  1176+49*(s-49)
                else
                  1275+51*(s-51)
              else
                if s<55 then
                  1378+53*(s-53)
                else
                  1485+55*(s-55)
            else
              if s<61 then
                if s<59 then
                  1596+57*(s-57)
                else
                  1711+59*(s-59)
              else
                if s<63 then
                  1830+61*(s-61)
                else
                  if s<64 then
                    1953
                  else
                    2016+64*(s-64)
      else
        if s<99 then
          if s<82 then
            if s<74 then
              if s<70 then
                if s<68 then
                  2145+66*(s-66)
                else
                  2278+68*(s-68)
              else
                if s<72 then
                  2415+70*(s-70)
                else
                  2556+72*(s-72)
            else
              if s<78 then
                if s<76 then
                  2701+74*(s-74)
                else
                  2850+76*(s-76)
              else
                if s<80 then
                  3003+78*(s-78)
                else
                  3160+80*(s-80)
          else
            if s<90 then
              if s<86 then
                if s<84 then
                  3321+82*(s-82)
                else
                  3486+84*(s-84)
              else
                if s<88 then
                  3655+86*(s-86)
                else
                  3828+88*(s-88)
            else
              if s<94 then
                if s<92 then
                  4005+90*(s-90)
                else
                  4186+92*(s-92)
              else
                if s<96 then
                  4371+94*(s-94)
                else
                  if s<97 then
                    4560
                  else
                    4656+97*(s-97)
        else
          if s<116 then
            if s<107 then
              if s<103 then
                if s<101 then
                  4851+99*(s-99)
                else
                  5050+101*(s-101)
              else
                if s<105 then
                  5253+103*(s-103)
                else
                  5460+105*(s-105)
            else
              if s<111 then
                if s<109 then
                  5671+107*(s-107)
                else
                  5886+109*(s-109)
              else
                if s<113 then
                  6105+111*(s-111)
                else
                  if s<114 then
                    6328
                  else
                    6441+114*(s-114)
          else
            if s<124 then
              if s<120 then
                if s<118 then
                  6670+116*(s-116)
                else
                  6903+118*(s-118)
              else
                if s<122 then
                  7140+120*(s-120)
                else
                  7381+122*(s-122)
            else
              if s<128 then
                if s<126 then
                  7626+124*(s-124)
                else
                  7875+126*(s-126)
              else
                if s<130 then
                  8128+128*(s-128)
                else
                  if s<131 then
                    8385
                  else
                    8515+131*(s-131)
    else
      if s<200 then
        if s<166 then
          if s<149 then
            if s<141 then
              if s<137 then
                if s<135 then
                  8778+1*(s-133)
                else
                  8781+3*(s-135)
              else
                if s<139 then
                  8788+5*(s-137)
                else
                  8799+7*(s-139)
            else
              if s<145 then
                if s<143 then
                  8814+9*(s-141)
                else
                  8833+11*(s-143)
              else
                if s<147 then
                  8856+13*(s-145)
                else
                  8883+15*(s-147)
          else
            if s<157 then
              if s<153 then
                if s<151 then
                  8914+17*(s-149)
                else
                  8949+19*(s-151)
              else
                if s<155 then
                  8988+21*(s-153)
                else
                  9031+23*(s-155)
            else
              if s<161 then
                if s<159 then
                  9078+25*(s-157)
                else
                  9129+27*(s-159)
              else
                if s<163 then
                  9184+29*(s-161)
                else
                  if s<164 then
                    9243
                  else
                    9274+32*(s-164)
        else
          if s<183 then
            if s<174 then
              if s<170 then
                if s<168 then
                  9339+34*(s-166)
                else
                  9408+36*(s-168)
              else
                if s<172 then
                  9481+38*(s-170)
                else
                  9558+40*(s-172)
            else
              if s<178 then
                if s<176 then
                  9639+42*(s-174)
                else
                  9724+44*(s-176)
              else
                if s<180 then
                  9813+46*(s-178)
                else
                  if s<181 then
                    9906
                  else
                    9954+49*(s-181)
          else
            if s<191 then
              if s<187 then
                if s<185 then
                  10053+51*(s-183)
                else
                  10156+53*(s-185)
              else
                if s<189 then
                  10263+55*(s-187)
                else
                  10374+57*(s-189)
            else
              if s<195 then
                if s<193 then
                  10489+59*(s-191)
                else
                  10608+61*(s-193)
              else
                if s<197 then
                  10731+63*(s-195)
                else
                  if s<198 then
                    10858
                  else
                    10923+66*(s-198)
      else
        if s<233 then
          if s<216 then
            if s<208 then
              if s<204 then
                if s<202 then
                  11056+68*(s-200)
                else
                  11193+70*(s-202)
              else
                if s<206 then
                  11334+72*(s-204)
                else
                  11479+74*(s-206)
            else
              if s<212 then
                if s<210 then
                  11628+76*(s-208)
                else
                  11781+78*(s-210)
              else
                if s<214 then
                  11938+80*(s-212)
                else
                  12099+82*(s-214)
          else
            if s<224 then
              if s<220 then
                if s<218 then
                  12264+84*(s-216)
                else
                  12433+86*(s-218)
              else
                if s<222 then
                  12606+88*(s-220)
                else
                  12783+90*(s-222)
            else
              if s<228 then
                if s<226 then
                  12964+92*(s-224)
                else
                  13149+94*(s-226)
              else
                if s<230 then
                  13338+96*(s-228)
                else
                  if s<231 then
                    13531
                  else
                    13629+99*(s-231)
        else
          if s<250 then
            if s<241 then
              if s<237 then
                if s<235 then
                  13828+101*(s-233)
                else
                  14031+103*(s-235)
              else
                if s<239 then
                  14238+105*(s-237)
                else
                  14449+107*(s-239)
            else
              if s<245 then
                if s<243 then
                  14664+109*(s-241)
                else
                  14883+111*(s-243)
              else
                if s<247 then
                  15106+113*(s-245)
                else
                  if s<248 then
                    15333
                  else
                    15448+116*(s-248)
          else
            if s<258 then
              if s<254 then
                if s<252 then
                  15681+118*(s-250)
                else
                  15918+120*(s-252)
              else
                if s<256 then
                  16159+122*(s-254)
                else
                  16404+124*(s-256)
            else
              if s<262 then
                if s<260 then
                  16653+126*(s-258)
                else
                  16906+128*(s-260)
              else
                if s<264 then
                  17163+130*(s-262)
                else
                  if s<265 then
                    17424
                  else
                    17556+133*(s-265)
  else
    if s<400 then
      if s<333 then
        if s<300 then
          if s<283 then
            if s<275 then
              if s<271 then
                if s<269 then
                  17907+72*(s-267)
                else
                  18052+73*(s-269)
              else
                if s<273 then
                  18198+73*(s-271)
                else
                  18345+74*(s-273)
            else
              if s<279 then
                if s<277 then
                  18493+74*(s-275)
                else
                  18642+75*(s-277)
              else
                if s<281 then
                  18792+75*(s-279)
                else
                  18943+76*(s-281)
          else
            if s<291 then
              if s<287 then
                if s<285 then
                  19095+76*(s-283)
                else
                  19248+77*(s-285)
              else
                if s<289 then
                  19402+77*(s-287)
                else
                  19557+78*(s-289)
            else
              if s<295 then
                if s<293 then
                  19713+78*(s-291)
                else
                  19870+79*(s-293)
              else
                if s<297 then
                  20028+79*(s-295)
                else
                  20187+80*(s-297)
        else
          if s<316 then
            if s<308 then
              if s<304 then
                20427+81*(s-300)
              else
                20751+82*(s-304)
            else
              if s<312 then
                21079+83*(s-308)
              else
                21411+84*(s-312)
          else
            if s<324 then
              if s<320 then
                21747+85*(s-316)
              else
                22087+86*(s-320)
            else
              if s<328 then
                22431+87*(s-324)
              else
                22779+88*(s-328)
      else
        if s<366 then
          if s<349 then
            if s<341 then
              if s<337 then
                23220+89*(s-333)
              else
                23577+90*(s-337)
            else
              if s<345 then
                23938+91*(s-341)
              else
                24303+92*(s-345)
          else
            if s<357 then
              if s<353 then
                24672+93*(s-349)
              else
                25045+94*(s-353)
            else
              if s<361 then
                25422+95*(s-357)
              else
                if s<363 then
                  25803+96*(s-361)
                else
                  if s<364 then
                    25995
                  else
                    26091+97*(s-364)
        else
          if s<383 then
            if s<374 then
              if s<370 then
                if s<368 then
                  26285+97*(s-366)
                else
                  26479+98*(s-368)
              else
                if s<372 then
                  26675+98*(s-370)
                else
                  26871+99*(s-372)
            else
              if s<378 then
                if s<376 then
                  27069+99*(s-374)
                else
                  27267+100*(s-376)
              else
                if s<380 then
                  27467+100*(s-378)
                else
                  27667+101*(s-380)
          else
            if s<391 then
              if s<387 then
                if s<385 then
                  27970+101*(s-383)
                else
                  28173+102*(s-385)
              else
                if s<389 then
                  28377+102*(s-387)
                else
                  28582+103*(s-389)
            else
              if s<395 then
                if s<393 then
                  28788+103*(s-391)
                else
                  28995+104*(s-393)
              else
                if s<397 then
                  29203+104*(s-395)
                else
                  29412+105*(s-397)
    else
      if s<467 then
        if s<433 then
          if s<416 then
            if s<408 then
              if s<404 then
                29727+106*(s-400)
              else
                30151+107*(s-404)
            else
              if s<412 then
                30579+108*(s-408)
              else
                31011+109*(s-412)
          else
            if s<424 then
              if s<420 then
                31447+110*(s-416)
              else
                31887+111*(s-420)
            else
              if s<428 then
                32331+112*(s-424)
              else
                32779+113*(s-428)
        else
          if s<450 then
            if s<441 then
              if s<437 then
                33345+114*(s-433)
              else
                33802+115*(s-437)
            else
              if s<445 then
                34263+116*(s-441)
              else
                if s<447 then
                  34728+117*(s-445)
                else
                  if s<448 then
                    34962
                  else
                    35079+118*(s-448)
          else
            if s<458 then
              if s<454 then
                if s<452 then
                  35315+118*(s-450)
                else
                  35551+119*(s-452)
              else
                if s<456 then
                  35789+119*(s-454)
                else
                  36027+120*(s-456)
            else
              if s<462 then
                if s<460 then
                  36267+120*(s-458)
                else
                  36507+121*(s-460)
              else
                if s<464 then
                  36749+121*(s-462)
                else
                  36991+122*(s-464)
      else
        if s<500 then
          if s<483 then
            if s<475 then
              if s<471 then
                if s<469 then
                  37357+122*(s-467)
                else
                  37602+123*(s-469)
              else
                if s<473 then
                  37848+123*(s-471)
                else
                  38095+124*(s-473)
            else
              if s<479 then
                if s<477 then
                  38343+124*(s-475)
                else
                  38592+125*(s-477)
              else
                if s<481 then
                  38842+125*(s-479)
                else
                  39093+126*(s-481)
          else
            if s<491 then
              if s<487 then
                if s<485 then
                  39345+126*(s-483)
                else
                  39598+127*(s-485)
              else
                if s<489 then
                  39852+127*(s-487)
                else
                  40107+128*(s-489)
            else
              if s<495 then
                if s<493 then
                  40363+128*(s-491)
                else
                  40620+129*(s-493)
              else
                if s<497 then
                  40878+129*(s-495)
                else
                  41137+130*(s-497)
        else
          if s<517 then
            if s<508 then
              if s<504 then
                41527+131*(s-500)
              else
                42051+132*(s-504)
            else
              if s<512 then
                42579+133*(s-508)
              else
                43111+134*(s-512)
          else
            if s<525 then
              if s<521 then
                if s<519 then
                  43782+135*(s-517)
                else
                  44060+145*(s-519)
              else
                if s<523 then
                  44350+145*(s-521)
                else
                  44640+146*(s-523)
            else
              if s<529 then
                if s<527 then
                  44932+146*(s-525)
                else
                  45224+147*(s-527)
              else
                if s<531 then
                  45517+147*(s-529)
                else
                  if s<532 then
                    45812
                  else
                    45959+148*(s-532)

private theorem slice_0 :
    FiniteBooleanRows.slice 534 32 (row 67 values) 0=true := by decide +kernel

private theorem slice_1 :
    FiniteBooleanRows.slice 534 32 (row 67 values) 1=true := by decide +kernel

private theorem slice_2 :
    FiniteBooleanRows.slice 534 32 (row 67 values) 2=true := by decide +kernel

private theorem slice_3 :
    FiniteBooleanRows.slice 534 32 (row 67 values) 3=true := by decide +kernel

private theorem slice_4 :
    FiniteBooleanRows.slice 534 32 (row 67 values) 4=true := by decide +kernel

private theorem slice_5 :
    FiniteBooleanRows.slice 534 32 (row 67 values) 5=true := by decide +kernel

private theorem slice_6 :
    FiniteBooleanRows.slice 534 32 (row 67 values) 6=true := by decide +kernel

private theorem slice_7 :
    FiniteBooleanRows.slice 534 32 (row 67 values) 7=true := by decide +kernel

private theorem slice_8 :
    FiniteBooleanRows.slice 534 32 (row 67 values) 8=true := by decide +kernel

private theorem slice_9 :
    FiniteBooleanRows.slice 534 32 (row 67 values) 9=true := by decide +kernel

private theorem slice_10 :
    FiniteBooleanRows.slice 534 32 (row 67 values) 10=true := by decide +kernel

private theorem slice_11 :
    FiniteBooleanRows.slice 534 32 (row 67 values) 11=true := by decide +kernel

private theorem slice_12 :
    FiniteBooleanRows.slice 534 32 (row 67 values) 12=true := by decide +kernel

private theorem slice_13 :
    FiniteBooleanRows.slice 534 32 (row 67 values) 13=true := by decide +kernel

private theorem slice_14 :
    FiniteBooleanRows.slice 534 32 (row 67 values) 14=true := by decide +kernel

private theorem slice_15 :
    FiniteBooleanRows.slice 534 32 (row 67 values) 15=true := by decide +kernel

private theorem slice_16 :
    FiniteBooleanRows.slice 534 32 (row 67 values) 16=true := by decide +kernel

private theorem rows : (List.range (order 67+1)).all (row 67 values)=true := by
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

theorem profile : Nonempty (Profile 67) :=
  profile_from_rows 67 values rows (by decide +kernel)

#print axioms profile

end Erdos556External.Even47ProfileData67
