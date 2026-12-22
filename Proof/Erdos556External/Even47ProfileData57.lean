module
import all Erdos556External.Even47ProfileWitness
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini. Private profile certificate for the half-length 57. -/
namespace Erdos556External.Even47ProfileData57

open Erdos556External.Even47Numerics
open Erdos556External.Even47ProfileWitness
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def values (s : Nat) : Nat :=
  if s<227 then
    if s<113 then
      if s<56 then
        if s<28 then
          if s<14 then
            if s<7 then
              if s<3 then
                if s<1 then
                  0
                else
                  0+1*(s-1)
              else
                if s<5 then
                  3+3*(s-3)
                else
                  10+5*(s-5)
            else
              if s<10 then
                if s<8 then
                  21
                else
                  28+8*(s-8)
              else
                if s<12 then
                  45+10*(s-10)
                else
                  66+12*(s-12)
          else
            if s<21 then
              if s<17 then
                if s<15 then
                  91
                else
                  105+15*(s-15)
              else
                if s<19 then
                  136+17*(s-17)
                else
                  171+19*(s-19)
            else
              if s<24 then
                if s<22 then
                  210
                else
                  231+22*(s-22)
              else
                if s<26 then
                  276+24*(s-24)
                else
                  325+26*(s-26)
        else
          if s<42 then
            if s<35 then
              if s<31 then
                if s<29 then
                  378
                else
                  406+29*(s-29)
              else
                if s<33 then
                  465+31*(s-31)
                else
                  528+33*(s-33)
            else
              if s<38 then
                if s<36 then
                  595
                else
                  630+36*(s-36)
              else
                if s<40 then
                  703+38*(s-38)
                else
                  780+40*(s-40)
          else
            if s<49 then
              if s<45 then
                if s<43 then
                  861
                else
                  903+43*(s-43)
              else
                if s<47 then
                  990+45*(s-45)
                else
                  1081+47*(s-47)
            else
              if s<52 then
                if s<50 then
                  1176
                else
                  1225+50*(s-50)
              else
                if s<54 then
                  1326+52*(s-52)
                else
                  1431+54*(s-54)
      else
        if s<84 then
          if s<70 then
            if s<63 then
              if s<59 then
                if s<57 then
                  1540
                else
                  1596+57*(s-57)
              else
                if s<61 then
                  1711+59*(s-59)
                else
                  1830+61*(s-61)
            else
              if s<66 then
                if s<64 then
                  1953
                else
                  2016+64*(s-64)
              else
                if s<68 then
                  2145+66*(s-66)
                else
                  2278+68*(s-68)
          else
            if s<77 then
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
              if s<80 then
                if s<78 then
                  2926
                else
                  3003+78*(s-78)
              else
                if s<82 then
                  3160+80*(s-80)
                else
                  3321+82*(s-82)
        else
          if s<98 then
            if s<91 then
              if s<87 then
                if s<85 then
                  3486
                else
                  3570+85*(s-85)
              else
                if s<89 then
                  3741+87*(s-87)
                else
                  3916+89*(s-89)
            else
              if s<94 then
                if s<92 then
                  4095
                else
                  4186+92*(s-92)
              else
                if s<96 then
                  4371+94*(s-94)
                else
                  4560+96*(s-96)
          else
            if s<105 then
              if s<101 then
                if s<99 then
                  4753
                else
                  4851+99*(s-99)
              else
                if s<103 then
                  5050+101*(s-101)
                else
                  5253+103*(s-103)
            else
              if s<109 then
                if s<107 then
                  5460+105*(s-105)
                else
                  5671+107*(s-107)
              else
                if s<111 then
                  5886+109*(s-109)
                else
                  6105+111*(s-111)
    else
      if s<170 then
        if s<141 then
          if s<127 then
            if s<120 then
              if s<116 then
                if s<114 then
                  6328
                else
                  6329+2*(s-114)
              else
                if s<118 then
                  6334+4*(s-116)
                else
                  6343+6*(s-118)
            else
              if s<123 then
                if s<121 then
                  6356
                else
                  6364+9*(s-121)
              else
                if s<125 then
                  6383+11*(s-123)
                else
                  6406+13*(s-125)
          else
            if s<134 then
              if s<130 then
                if s<128 then
                  6433
                else
                  6448+16*(s-128)
              else
                if s<132 then
                  6481+18*(s-130)
                else
                  6518+20*(s-132)
            else
              if s<137 then
                if s<135 then
                  6559
                else
                  6581+23*(s-135)
              else
                if s<139 then
                  6628+25*(s-137)
                else
                  6679+27*(s-139)
        else
          if s<155 then
            if s<148 then
              if s<144 then
                if s<142 then
                  6734
                else
                  6763+30*(s-142)
              else
                if s<146 then
                  6824+32*(s-144)
                else
                  6889+34*(s-146)
            else
              if s<151 then
                if s<149 then
                  6958
                else
                  6994+37*(s-149)
              else
                if s<153 then
                  7069+39*(s-151)
                else
                  7148+41*(s-153)
          else
            if s<162 then
              if s<158 then
                if s<156 then
                  7231
                else
                  7274+44*(s-156)
              else
                if s<160 then
                  7363+46*(s-158)
                else
                  7456+48*(s-160)
            else
              if s<166 then
                if s<164 then
                  7553+50*(s-162)
                else
                  7654+52*(s-164)
              else
                if s<168 then
                  7759+54*(s-166)
                else
                  7868+56*(s-168)
      else
        if s<198 then
          if s<184 then
            if s<177 then
              if s<173 then
                if s<171 then
                  7981
                else
                  8039+59*(s-171)
              else
                if s<175 then
                  8158+61*(s-173)
                else
                  8281+63*(s-175)
            else
              if s<180 then
                if s<178 then
                  8408
                else
                  8473+66*(s-178)
              else
                if s<182 then
                  8606+68*(s-180)
                else
                  8743+70*(s-182)
          else
            if s<191 then
              if s<187 then
                if s<185 then
                  8884
                else
                  8956+73*(s-185)
              else
                if s<189 then
                  9103+75*(s-187)
                else
                  9254+77*(s-189)
            else
              if s<194 then
                if s<192 then
                  9409
                else
                  9488+80*(s-192)
              else
                if s<196 then
                  9649+82*(s-194)
                else
                  9814+84*(s-196)
        else
          if s<212 then
            if s<205 then
              if s<201 then
                if s<199 then
                  9983
                else
                  10069+87*(s-199)
              else
                if s<203 then
                  10244+89*(s-201)
                else
                  10423+91*(s-203)
            else
              if s<208 then
                if s<206 then
                  10606
                else
                  10699+94*(s-206)
              else
                if s<210 then
                  10888+96*(s-208)
                else
                  11081+98*(s-210)
          else
            if s<219 then
              if s<215 then
                if s<213 then
                  11278
                else
                  11378+101*(s-213)
              else
                if s<217 then
                  11581+103*(s-215)
                else
                  11788+105*(s-217)
            else
              if s<223 then
                if s<221 then
                  11999+107*(s-219)
                else
                  12214+109*(s-221)
              else
                if s<225 then
                  12433+111*(s-223)
                else
                  12656+113*(s-225)
  else
    if s<340 then
      if s<283 then
        if s<255 then
          if s<241 then
            if s<234 then
              if s<230 then
                if s<228 then
                  13007
                else
                  13069+63*(s-228)
              else
                if s<232 then
                  13195+63*(s-230)
                else
                  13321+64*(s-232)
            else
              if s<237 then
                13449+64*(s-234)
              else
                13642+65*(s-237)
          else
            if s<248 then
              if s<244 then
                13903+66*(s-241)
              else
                14101+67*(s-244)
            else
              if s<251 then
                14369+68*(s-248)
              else
                if s<253 then
                  14573+68*(s-251)
                else
                  14710+69*(s-253)
        else
          if s<269 then
            if s<262 then
              if s<258 then
                if s<256 then
                  14848
                else
                  14917+70*(s-256)
              else
                if s<260 then
                  15057+70*(s-258)
                else
                  15197+71*(s-260)
            else
              if s<265 then
                15339+71*(s-262)
              else
                15553+72*(s-265)
          else
            if s<276 then
              if s<272 then
                15842+73*(s-269)
              else
                16061+74*(s-272)
            else
              if s<279 then
                16357+75*(s-276)
              else
                if s<281 then
                  16582+75*(s-279)
                else
                  16733+76*(s-281)
      else
        if s<311 then
          if s<297 then
            if s<290 then
              if s<286 then
                if s<284 then
                  16885
                else
                  16961+77*(s-284)
              else
                if s<288 then
                  17115+77*(s-286)
                else
                  17269+78*(s-288)
            else
              if s<293 then
                17425+78*(s-290)
              else
                17660+79*(s-293)
          else
            if s<304 then
              if s<300 then
                17977+80*(s-297)
              else
                18217+81*(s-300)
            else
              if s<307 then
                18541+82*(s-304)
              else
                if s<309 then
                  18787+82*(s-307)
                else
                  18952+83*(s-309)
        else
          if s<325 then
            if s<318 then
              if s<314 then
                if s<312 then
                  19118
                else
                  19201+84*(s-312)
              else
                if s<316 then
                  19369+84*(s-314)
                else
                  19537+85*(s-316)
            else
              if s<321 then
                19707+85*(s-318)
              else
                19963+86*(s-321)
          else
            if s<332 then
              if s<328 then
                20308+87*(s-325)
              else
                20569+88*(s-328)
            else
              if s<336 then
                20921+89*(s-332)
              else
                21277+90*(s-336)
    else
      if s<397 then
        if s<368 then
          if s<354 then
            if s<347 then
              if s<343 then
                21637+91*(s-340)
              else
                if s<345 then
                  21910+91*(s-343)
                else
                  22093+92*(s-345)
            else
              if s<350 then
                if s<348 then
                  22277
                else
                  22369+93*(s-348)
              else
                if s<352 then
                  22555+93*(s-350)
                else
                  22741+94*(s-352)
          else
            if s<361 then
              if s<357 then
                22929+94*(s-354)
              else
                23212+95*(s-357)
            else
              if s<364 then
                23593+96*(s-361)
              else
                23881+97*(s-364)
        else
          if s<382 then
            if s<375 then
              if s<371 then
                24269+98*(s-368)
              else
                if s<373 then
                  24563+98*(s-371)
                else
                  24760+99*(s-373)
            else
              if s<378 then
                if s<376 then
                  24958
                else
                  25057+100*(s-376)
              else
                if s<380 then
                  25257+100*(s-378)
                else
                  25457+101*(s-380)
          else
            if s<389 then
              if s<385 then
                25659+101*(s-382)
              else
                25963+102*(s-385)
            else
              if s<393 then
                26372+103*(s-389)
              else
                26785+104*(s-393)
      else
        if s<425 then
          if s<411 then
            if s<404 then
              if s<400 then
                27202+105*(s-397)
              else
                27517+106*(s-400)
            else
              if s<407 then
                27941+107*(s-404)
              else
                if s<409 then
                  28262+107*(s-407)
                else
                  28477+108*(s-409)
          else
            if s<418 then
              if s<414 then
                if s<412 then
                  28693
                else
                  28801+109*(s-412)
              else
                if s<416 then
                  29019+109*(s-414)
                else
                  29237+110*(s-416)
            else
              if s<421 then
                29457+110*(s-418)
              else
                29788+111*(s-421)
        else
          if s<439 then
            if s<432 then
              if s<428 then
                30233+112*(s-425)
              else
                30569+113*(s-428)
            else
              if s<435 then
                31021+114*(s-432)
              else
                if s<437 then
                  31363+114*(s-435)
                else
                  31592+115*(s-437)
          else
            if s<446 then
              if s<442 then
                if s<440 then
                  31822
                else
                  31937+116*(s-440)
              else
                if s<444 then
                  32169+116*(s-442)
                else
                  32401+117*(s-444)
            else
              if s<450 then
                if s<448 then
                  32635+117*(s-446)
                else
                  32869+118*(s-448)
              else
                if s<452 then
                  33105+118*(s-450)
                else
                  33341+119*(s-452)

private theorem slice_0 :
    FiniteBooleanRows.slice 454 32 (row 57 values) 0=true := by decide +kernel

private theorem slice_1 :
    FiniteBooleanRows.slice 454 32 (row 57 values) 1=true := by decide +kernel

private theorem slice_2 :
    FiniteBooleanRows.slice 454 32 (row 57 values) 2=true := by decide +kernel

private theorem slice_3 :
    FiniteBooleanRows.slice 454 32 (row 57 values) 3=true := by decide +kernel

private theorem slice_4 :
    FiniteBooleanRows.slice 454 32 (row 57 values) 4=true := by decide +kernel

private theorem slice_5 :
    FiniteBooleanRows.slice 454 32 (row 57 values) 5=true := by decide +kernel

private theorem slice_6 :
    FiniteBooleanRows.slice 454 32 (row 57 values) 6=true := by decide +kernel

private theorem slice_7 :
    FiniteBooleanRows.slice 454 32 (row 57 values) 7=true := by decide +kernel

private theorem slice_8 :
    FiniteBooleanRows.slice 454 32 (row 57 values) 8=true := by decide +kernel

private theorem slice_9 :
    FiniteBooleanRows.slice 454 32 (row 57 values) 9=true := by decide +kernel

private theorem slice_10 :
    FiniteBooleanRows.slice 454 32 (row 57 values) 10=true := by decide +kernel

private theorem slice_11 :
    FiniteBooleanRows.slice 454 32 (row 57 values) 11=true := by decide +kernel

private theorem slice_12 :
    FiniteBooleanRows.slice 454 32 (row 57 values) 12=true := by decide +kernel

private theorem slice_13 :
    FiniteBooleanRows.slice 454 32 (row 57 values) 13=true := by decide +kernel

private theorem slice_14 :
    FiniteBooleanRows.slice 454 32 (row 57 values) 14=true := by decide +kernel

private theorem rows : (List.range (order 57+1)).all (row 57 values)=true := by
  apply FiniteBooleanRows.of_slices (width := 32) (by decide)
  intro i within
  change i<15 at within
  have possible : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 := by omega
  rcases possible with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

theorem profile : Nonempty (Profile 57) :=
  profile_from_rows 57 values rows (by decide +kernel)

#print axioms profile

end Erdos556External.Even47ProfileData57
