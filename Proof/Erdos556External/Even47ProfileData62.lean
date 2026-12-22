module
import all Erdos556External.Even47ProfileWitness
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini. Private profile certificate for the half-length 62. -/
namespace Erdos556External.Even47ProfileData62

open Erdos556External.Even47Numerics
open Erdos556External.Even47ProfileWitness
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def values (s : Nat) : Nat :=
  if s<247 then
    if s<123 then
      if s<61 then
        if s<30 then
          if s<15 then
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
              if s<11 then
                if s<9 then
                  21+7*(s-7)
                else
                  36+9*(s-9)
              else
                if s<13 then
                  55+11*(s-11)
                else
                  78+13*(s-13)
          else
            if s<22 then
              if s<18 then
                if s<16 then
                  105
                else
                  120+16*(s-16)
              else
                if s<20 then
                  153+18*(s-18)
                else
                  190+20*(s-20)
            else
              if s<26 then
                if s<24 then
                  231+22*(s-22)
                else
                  276+24*(s-24)
              else
                if s<28 then
                  325+26*(s-26)
                else
                  378+28*(s-28)
        else
          if s<45 then
            if s<37 then
              if s<33 then
                if s<31 then
                  435
                else
                  465+31*(s-31)
              else
                if s<35 then
                  528+33*(s-33)
                else
                  595+35*(s-35)
            else
              if s<41 then
                if s<39 then
                  666+37*(s-37)
                else
                  741+39*(s-39)
              else
                if s<43 then
                  820+41*(s-41)
                else
                  903+43*(s-43)
          else
            if s<53 then
              if s<49 then
                if s<47 then
                  990+45*(s-45)
                else
                  1081+47*(s-47)
              else
                if s<51 then
                  1176+49*(s-49)
                else
                  1275+51*(s-51)
            else
              if s<57 then
                if s<55 then
                  1378+53*(s-53)
                else
                  1485+55*(s-55)
              else
                if s<59 then
                  1596+57*(s-57)
                else
                  1711+59*(s-59)
      else
        if s<92 then
          if s<76 then
            if s<68 then
              if s<64 then
                if s<62 then
                  1830
                else
                  1891+62*(s-62)
              else
                if s<66 then
                  2016+64*(s-64)
                else
                  2145+66*(s-66)
            else
              if s<72 then
                if s<70 then
                  2278+68*(s-68)
                else
                  2415+70*(s-70)
              else
                if s<74 then
                  2556+72*(s-72)
                else
                  2701+74*(s-74)
          else
            if s<84 then
              if s<80 then
                if s<78 then
                  2850+76*(s-76)
                else
                  3003+78*(s-78)
              else
                if s<82 then
                  3160+80*(s-80)
                else
                  3321+82*(s-82)
            else
              if s<88 then
                if s<86 then
                  3486+84*(s-84)
                else
                  3655+86*(s-86)
              else
                if s<90 then
                  3828+88*(s-88)
                else
                  4005+90*(s-90)
        else
          if s<107 then
            if s<99 then
              if s<95 then
                if s<93 then
                  4186
                else
                  4278+93*(s-93)
              else
                if s<97 then
                  4465+95*(s-95)
                else
                  4656+97*(s-97)
            else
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
            if s<115 then
              if s<111 then
                if s<109 then
                  5671+107*(s-107)
                else
                  5886+109*(s-109)
              else
                if s<113 then
                  6105+111*(s-111)
                else
                  6328+113*(s-113)
            else
              if s<119 then
                if s<117 then
                  6555+115*(s-115)
                else
                  6786+117*(s-117)
              else
                if s<121 then
                  7021+119*(s-119)
                else
                  7260+121*(s-121)
    else
      if s<185 then
        if s<154 then
          if s<138 then
            if s<130 then
              if s<126 then
                if s<124 then
                  7503
                else
                  7504+2*(s-124)
              else
                if s<128 then
                  7509+4*(s-126)
                else
                  7518+6*(s-128)
            else
              if s<134 then
                if s<132 then
                  7531+8*(s-130)
                else
                  7548+10*(s-132)
              else
                if s<136 then
                  7569+12*(s-134)
                else
                  7594+14*(s-136)
          else
            if s<146 then
              if s<142 then
                if s<140 then
                  7623+16*(s-138)
                else
                  7656+18*(s-140)
              else
                if s<144 then
                  7693+20*(s-142)
                else
                  7734+22*(s-144)
            else
              if s<150 then
                if s<148 then
                  7779+24*(s-146)
                else
                  7828+26*(s-148)
              else
                if s<152 then
                  7881+28*(s-150)
                else
                  7938+30*(s-152)
        else
          if s<169 then
            if s<161 then
              if s<157 then
                if s<155 then
                  7999
                else
                  8031+33*(s-155)
              else
                if s<159 then
                  8098+35*(s-157)
                else
                  8169+37*(s-159)
            else
              if s<165 then
                if s<163 then
                  8244+39*(s-161)
                else
                  8323+41*(s-163)
              else
                if s<167 then
                  8406+43*(s-165)
                else
                  8493+45*(s-167)
          else
            if s<177 then
              if s<173 then
                if s<171 then
                  8584+47*(s-169)
                else
                  8679+49*(s-171)
              else
                if s<175 then
                  8778+51*(s-173)
                else
                  8881+53*(s-175)
            else
              if s<181 then
                if s<179 then
                  8988+55*(s-177)
                else
                  9099+57*(s-179)
              else
                if s<183 then
                  9214+59*(s-181)
                else
                  9333+61*(s-183)
      else
        if s<216 then
          if s<200 then
            if s<192 then
              if s<188 then
                if s<186 then
                  9456
                else
                  9519+64*(s-186)
              else
                if s<190 then
                  9648+66*(s-188)
                else
                  9781+68*(s-190)
            else
              if s<196 then
                if s<194 then
                  9918+70*(s-192)
                else
                  10059+72*(s-194)
              else
                if s<198 then
                  10204+74*(s-196)
                else
                  10353+76*(s-198)
          else
            if s<208 then
              if s<204 then
                if s<202 then
                  10506+78*(s-200)
                else
                  10663+80*(s-202)
              else
                if s<206 then
                  10824+82*(s-204)
                else
                  10989+84*(s-206)
            else
              if s<212 then
                if s<210 then
                  11158+86*(s-208)
                else
                  11331+88*(s-210)
              else
                if s<214 then
                  11508+90*(s-212)
                else
                  11689+92*(s-214)
        else
          if s<231 then
            if s<223 then
              if s<219 then
                if s<217 then
                  11874
                else
                  11968+95*(s-217)
              else
                if s<221 then
                  12159+97*(s-219)
                else
                  12354+99*(s-221)
            else
              if s<227 then
                if s<225 then
                  12553+101*(s-223)
                else
                  12756+103*(s-225)
              else
                if s<229 then
                  12963+105*(s-227)
                else
                  13174+107*(s-229)
          else
            if s<239 then
              if s<235 then
                if s<233 then
                  13389+109*(s-231)
                else
                  13608+111*(s-233)
              else
                if s<237 then
                  13831+113*(s-235)
                else
                  14058+115*(s-237)
            else
              if s<243 then
                if s<241 then
                  14289+117*(s-239)
                else
                  14524+119*(s-241)
              else
                if s<245 then
                  14763+121*(s-243)
                else
                  15006+123*(s-245)
  else
    if s<370 then
      if s<308 then
        if s<277 then
          if s<262 then
            if s<254 then
              if s<250 then
                if s<248 then
                  15357
                else
                  15424+68*(s-248)
              else
                if s<252 then
                  15560+68*(s-250)
                else
                  15696+69*(s-252)
            else
              if s<258 then
                if s<256 then
                  15834+69*(s-254)
                else
                  15972+70*(s-256)
              else
                if s<260 then
                  16112+70*(s-258)
                else
                  16252+71*(s-260)
          else
            if s<269 then
              if s<265 then
                16394+71*(s-262)
              else
                16608+72*(s-265)
            else
              if s<273 then
                16897+73*(s-269)
              else
                17190+74*(s-273)
        else
          if s<292 then
            if s<284 then
              if s<280 then
                17487+75*(s-277)
              else
                17712+76*(s-280)
            else
              if s<288 then
                18016+77*(s-284)
              else
                18324+78*(s-288)
          else
            if s<300 then
              if s<296 then
                18636+79*(s-292)
              else
                18952+80*(s-296)
            else
              if s<304 then
                19272+81*(s-300)
              else
                19596+82*(s-304)
      else
        if s<339 then
          if s<323 then
            if s<315 then
              if s<311 then
                19924+83*(s-308)
              else
                if s<313 then
                  20173+83*(s-311)
                else
                  20340+84*(s-313)
            else
              if s<319 then
                if s<317 then
                  20508+84*(s-315)
                else
                  20677+85*(s-317)
              else
                if s<321 then
                  20847+85*(s-319)
                else
                  21018+86*(s-321)
          else
            if s<331 then
              if s<327 then
                if s<325 then
                  21190+86*(s-323)
                else
                  21363+87*(s-325)
              else
                if s<329 then
                  21537+87*(s-327)
                else
                  21712+88*(s-329)
            else
              if s<335 then
                if s<333 then
                  21888+88*(s-331)
                else
                  22065+89*(s-333)
              else
                if s<337 then
                  22243+89*(s-335)
                else
                  22422+90*(s-337)
        else
          if s<354 then
            if s<346 then
              if s<342 then
                if s<340 then
                  22602
                else
                  22692+91*(s-340)
              else
                if s<344 then
                  22874+91*(s-342)
                else
                  23056+92*(s-344)
            else
              if s<350 then
                if s<348 then
                  23240+92*(s-346)
                else
                  23424+93*(s-348)
              else
                if s<352 then
                  23610+93*(s-350)
                else
                  23796+94*(s-352)
          else
            if s<362 then
              if s<358 then
                if s<356 then
                  23984+94*(s-354)
                else
                  24172+95*(s-356)
              else
                if s<360 then
                  24362+95*(s-358)
                else
                  24552+96*(s-360)
            else
              if s<366 then
                if s<364 then
                  24744+96*(s-362)
                else
                  24936+97*(s-364)
              else
                if s<368 then
                  25130+97*(s-366)
                else
                  25324+98*(s-368)
    else
      if s<432 then
        if s<401 then
          if s<385 then
            if s<377 then
              if s<373 then
                25520+98*(s-370)
              else
                25815+99*(s-373)
            else
              if s<381 then
                26212+100*(s-377)
              else
                26613+101*(s-381)
          else
            if s<393 then
              if s<389 then
                27018+102*(s-385)
              else
                27427+103*(s-389)
            else
              if s<397 then
                27840+104*(s-393)
              else
                28257+105*(s-397)
        else
          if s<416 then
            if s<408 then
              if s<404 then
                28678+106*(s-401)
              else
                28996+107*(s-404)
            else
              if s<412 then
                29424+108*(s-408)
              else
                29856+109*(s-412)
          else
            if s<424 then
              if s<420 then
                30292+110*(s-416)
              else
                30732+111*(s-420)
            else
              if s<428 then
                31176+112*(s-424)
              else
                31624+113*(s-428)
      else
        if s<463 then
          if s<447 then
            if s<439 then
              if s<435 then
                32076+114*(s-432)
              else
                if s<437 then
                  32418+114*(s-435)
                else
                  32647+115*(s-437)
            else
              if s<443 then
                if s<441 then
                  32877+115*(s-439)
                else
                  33108+116*(s-441)
              else
                if s<445 then
                  33340+116*(s-443)
                else
                  33573+117*(s-445)
          else
            if s<455 then
              if s<451 then
                if s<449 then
                  33807+117*(s-447)
                else
                  34042+118*(s-449)
              else
                if s<453 then
                  34278+118*(s-451)
                else
                  34515+119*(s-453)
            else
              if s<459 then
                if s<457 then
                  34753+119*(s-455)
                else
                  34992+120*(s-457)
              else
                if s<461 then
                  35232+120*(s-459)
                else
                  35473+121*(s-461)
        else
          if s<478 then
            if s<470 then
              if s<466 then
                if s<464 then
                  35715
                else
                  35836+122*(s-464)
              else
                if s<468 then
                  36080+122*(s-466)
                else
                  36324+123*(s-468)
            else
              if s<474 then
                if s<472 then
                  36570+123*(s-470)
                else
                  36816+124*(s-472)
              else
                if s<476 then
                  37064+124*(s-474)
                else
                  37312+125*(s-476)
          else
            if s<486 then
              if s<482 then
                if s<480 then
                  37562+125*(s-478)
                else
                  37812+126*(s-480)
              else
                if s<484 then
                  38064+126*(s-482)
                else
                  38316+127*(s-484)
            else
              if s<490 then
                if s<488 then
                  38570+127*(s-486)
                else
                  38824+128*(s-488)
              else
                if s<492 then
                  39080+128*(s-490)
                else
                  39336+129*(s-492)

private theorem slice_0 :
    FiniteBooleanRows.slice 494 32 (row 62 values) 0=true := by decide +kernel

private theorem slice_1 :
    FiniteBooleanRows.slice 494 32 (row 62 values) 1=true := by decide +kernel

private theorem slice_2 :
    FiniteBooleanRows.slice 494 32 (row 62 values) 2=true := by decide +kernel

private theorem slice_3 :
    FiniteBooleanRows.slice 494 32 (row 62 values) 3=true := by decide +kernel

private theorem slice_4 :
    FiniteBooleanRows.slice 494 32 (row 62 values) 4=true := by decide +kernel

private theorem slice_5 :
    FiniteBooleanRows.slice 494 32 (row 62 values) 5=true := by decide +kernel

private theorem slice_6 :
    FiniteBooleanRows.slice 494 32 (row 62 values) 6=true := by decide +kernel

private theorem slice_7 :
    FiniteBooleanRows.slice 494 32 (row 62 values) 7=true := by decide +kernel

private theorem slice_8 :
    FiniteBooleanRows.slice 494 32 (row 62 values) 8=true := by decide +kernel

private theorem slice_9 :
    FiniteBooleanRows.slice 494 32 (row 62 values) 9=true := by decide +kernel

private theorem slice_10 :
    FiniteBooleanRows.slice 494 32 (row 62 values) 10=true := by decide +kernel

private theorem slice_11 :
    FiniteBooleanRows.slice 494 32 (row 62 values) 11=true := by decide +kernel

private theorem slice_12 :
    FiniteBooleanRows.slice 494 32 (row 62 values) 12=true := by decide +kernel

private theorem slice_13 :
    FiniteBooleanRows.slice 494 32 (row 62 values) 13=true := by decide +kernel

private theorem slice_14 :
    FiniteBooleanRows.slice 494 32 (row 62 values) 14=true := by decide +kernel

private theorem slice_15 :
    FiniteBooleanRows.slice 494 32 (row 62 values) 15=true := by decide +kernel

private theorem rows : (List.range (order 62+1)).all (row 62 values)=true := by
  apply FiniteBooleanRows.of_slices (width := 32) (by decide)
  intro i within
  change i<16 at within
  have possible : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14
    ∨ i=15 := by omega
  rcases possible with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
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

theorem profile : Nonempty (Profile 62) :=
  profile_from_rows 62 values rows (by decide +kernel)

#print axioms profile

end Erdos556External.Even47ProfileData62
