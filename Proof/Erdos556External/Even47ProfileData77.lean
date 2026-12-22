module
import all Erdos556External.Even47ProfileWitness
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini. Private profile certificate for the half-length 77. -/
namespace Erdos556External.Even47ProfileData77

open Erdos556External.Even47Numerics
open Erdos556External.Even47ProfileWitness
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def values (s : Nat) : Nat :=
  if s<307 then
    if s<153 then
      if s<76 then
        if s<38 then
          if s<19 then
            if s<9 then
              if s<4 then
                if s<2 then
                  0+0*(s-0)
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
            if s<66 then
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
              if s<71 then
                if s<68 then
                  2145+66*(s-66)
                else
                  if s<69 then
                    2278
                  else
                    2346+69*(s-69)
              else
                if s<73 then
                  2485+71*(s-71)
                else
                  if s<74 then
                    2628
                  else
                    2701+74*(s-74)
      else
        if s<114 then
          if s<95 then
            if s<85 then
              if s<80 then
                if s<78 then
                  2850+76*(s-76)
                else
                  3003+78*(s-78)
              else
                if s<82 then
                  3160+80*(s-80)
                else
                  if s<83 then
                    3321
                  else
                    3403+83*(s-83)
            else
              if s<90 then
                if s<87 then
                  3570+85*(s-85)
                else
                  if s<88 then
                    3741
                  else
                    3828+88*(s-88)
              else
                if s<92 then
                  4005+90*(s-90)
                else
                  if s<93 then
                    4186
                  else
                    4278+93*(s-93)
          else
            if s<104 then
              if s<99 then
                if s<97 then
                  4465+95*(s-95)
                else
                  4656+97*(s-97)
              else
                if s<101 then
                  4851+99*(s-99)
                else
                  if s<102 then
                    5050
                  else
                    5151+102*(s-102)
            else
              if s<109 then
                if s<106 then
                  5356+104*(s-104)
                else
                  if s<107 then
                    5565
                  else
                    5671+107*(s-107)
              else
                if s<111 then
                  5886+109*(s-109)
                else
                  if s<112 then
                    6105
                  else
                    6216+112*(s-112)
        else
          if s<133 then
            if s<123 then
              if s<118 then
                if s<116 then
                  6441+114*(s-114)
                else
                  6670+116*(s-116)
              else
                if s<120 then
                  6903+118*(s-118)
                else
                  if s<121 then
                    7140
                  else
                    7260+121*(s-121)
            else
              if s<128 then
                if s<125 then
                  7503+123*(s-123)
                else
                  if s<126 then
                    7750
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
            if s<143 then
              if s<138 then
                if s<135 then
                  8778+133*(s-133)
                else
                  if s<136 then
                    9045
                  else
                    9180+136*(s-136)
              else
                if s<140 then
                  9453+138*(s-138)
                else
                  if s<141 then
                    9730
                  else
                    9870+141*(s-141)
            else
              if s<148 then
                if s<145 then
                  10153+143*(s-143)
                else
                  if s<146 then
                    10440
                  else
                    10585+146*(s-146)
              else
                if s<150 then
                  10878+148*(s-148)
                else
                  if s<151 then
                    11175
                  else
                    11325+151*(s-151)
    else
      if s<230 then
        if s<191 then
          if s<172 then
            if s<162 then
              if s<157 then
                if s<155 then
                  11628+1*(s-153)
                else
                  11631+3*(s-155)
              else
                if s<159 then
                  11638+5*(s-157)
                else
                  if s<160 then
                    11649
                  else
                    11656+8*(s-160)
            else
              if s<167 then
                if s<164 then
                  11673+10*(s-162)
                else
                  if s<165 then
                    11694
                  else
                    11706+13*(s-165)
              else
                if s<169 then
                  11733+15*(s-167)
                else
                  if s<170 then
                    11764
                  else
                    11781+18*(s-170)
          else
            if s<181 then
              if s<176 then
                if s<174 then
                  11818+20*(s-172)
                else
                  11859+22*(s-174)
              else
                if s<178 then
                  11904+24*(s-176)
                else
                  if s<179 then
                    11953
                  else
                    11979+27*(s-179)
            else
              if s<186 then
                if s<183 then
                  12034+29*(s-181)
                else
                  if s<184 then
                    12093
                  else
                    12124+32*(s-184)
              else
                if s<188 then
                  12189+34*(s-186)
                else
                  if s<189 then
                    12258
                  else
                    12294+37*(s-189)
        else
          if s<210 then
            if s<200 then
              if s<195 then
                if s<193 then
                  12369+39*(s-191)
                else
                  12448+41*(s-193)
              else
                if s<197 then
                  12531+43*(s-195)
                else
                  if s<198 then
                    12618
                  else
                    12663+46*(s-198)
            else
              if s<205 then
                if s<202 then
                  12756+48*(s-200)
                else
                  if s<203 then
                    12853
                  else
                    12903+51*(s-203)
              else
                if s<207 then
                  13006+53*(s-205)
                else
                  if s<208 then
                    13113
                  else
                    13168+56*(s-208)
          else
            if s<220 then
              if s<215 then
                if s<212 then
                  13281+58*(s-210)
                else
                  if s<213 then
                    13398
                  else
                    13458+61*(s-213)
              else
                if s<217 then
                  13581+63*(s-215)
                else
                  if s<218 then
                    13708
                  else
                    13773+66*(s-218)
            else
              if s<225 then
                if s<222 then
                  13906+68*(s-220)
                else
                  if s<223 then
                    14043
                  else
                    14113+71*(s-223)
              else
                if s<227 then
                  14256+73*(s-225)
                else
                  if s<228 then
                    14403
                  else
                    14478+76*(s-228)
      else
        if s<268 then
          if s<249 then
            if s<239 then
              if s<234 then
                if s<232 then
                  14631+78*(s-230)
                else
                  14788+80*(s-232)
              else
                if s<236 then
                  14949+82*(s-234)
                else
                  if s<237 then
                    15114
                  else
                    15198+85*(s-237)
            else
              if s<244 then
                if s<241 then
                  15369+87*(s-239)
                else
                  if s<242 then
                    15544
                  else
                    15633+90*(s-242)
              else
                if s<246 then
                  15814+92*(s-244)
                else
                  if s<247 then
                    15999
                  else
                    16093+95*(s-247)
          else
            if s<258 then
              if s<253 then
                if s<251 then
                  16284+97*(s-249)
                else
                  16479+99*(s-251)
              else
                if s<255 then
                  16678+101*(s-253)
                else
                  if s<256 then
                    16881
                  else
                    16984+104*(s-256)
            else
              if s<263 then
                if s<260 then
                  17193+106*(s-258)
                else
                  if s<261 then
                    17406
                  else
                    17514+109*(s-261)
              else
                if s<265 then
                  17733+111*(s-263)
                else
                  if s<266 then
                    17956
                  else
                    18069+114*(s-266)
        else
          if s<287 then
            if s<277 then
              if s<272 then
                if s<270 then
                  18298+116*(s-268)
                else
                  18531+118*(s-270)
              else
                if s<274 then
                  18768+120*(s-272)
                else
                  if s<275 then
                    19009
                  else
                    19131+123*(s-275)
            else
              if s<282 then
                if s<279 then
                  19378+125*(s-277)
                else
                  if s<280 then
                    19629
                  else
                    19756+128*(s-280)
              else
                if s<284 then
                  20013+130*(s-282)
                else
                  if s<285 then
                    20274
                  else
                    20406+133*(s-285)
          else
            if s<297 then
              if s<292 then
                if s<289 then
                  20673+135*(s-287)
                else
                  if s<290 then
                    20944
                  else
                    21081+138*(s-290)
              else
                if s<294 then
                  21358+140*(s-292)
                else
                  if s<295 then
                    21639
                  else
                    21781+143*(s-295)
            else
              if s<302 then
                if s<299 then
                  22068+145*(s-297)
                else
                  if s<300 then
                    22359
                  else
                    22506+148*(s-300)
              else
                if s<304 then
                  22803+150*(s-302)
                else
                  if s<305 then
                    23104
                  else
                    23256+153*(s-305)
  else
    if s<460 then
      if s<383 then
        if s<345 then
          if s<326 then
            if s<316 then
              if s<311 then
                if s<309 then
                  23607+82*(s-307)
                else
                  23772+83*(s-309)
              else
                if s<313 then
                  23938+83*(s-311)
                else
                  24105+84*(s-313)
            else
              if s<321 then
                24357+85*(s-316)
              else
                if s<323 then
                  24783+86*(s-321)
                else
                  if s<324 then
                    24955
                  else
                    25041+87*(s-324)
          else
            if s<335 then
              if s<330 then
                if s<328 then
                  25215+87*(s-326)
                else
                  25389+88*(s-328)
              else
                if s<332 then
                  25565+88*(s-330)
                else
                  25741+89*(s-332)
            else
              if s<340 then
                if s<337 then
                  26008+89*(s-335)
                else
                  26187+90*(s-337)
              else
                26457+91*(s-340)
        else
          if s<364 then
            if s<354 then
              if s<349 then
                26913+92*(s-345)
              else
                if s<351 then
                  27282+93*(s-349)
                else
                  if s<352 then
                    27468
                  else
                    27561+94*(s-352)
            else
              if s<359 then
                if s<356 then
                  27749+94*(s-354)
                else
                  27937+95*(s-356)
              else
                if s<361 then
                  28222+95*(s-359)
                else
                  28413+96*(s-361)
          else
            if s<373 then
              if s<368 then
                28701+97*(s-364)
              else
                29089+98*(s-368)
            else
              if s<378 then
                if s<375 then
                  29580+99*(s-373)
                else
                  if s<376 then
                    29778
                  else
                    29877+100*(s-376)
              else
                if s<380 then
                  30077+100*(s-378)
                else
                  30277+101*(s-380)
      else
        if s<421 then
          if s<402 then
            if s<392 then
              if s<387 then
                if s<385 then
                  30580+101*(s-383)
                else
                  30783+102*(s-385)
              else
                if s<389 then
                  30987+102*(s-387)
                else
                  31192+103*(s-389)
            else
              if s<397 then
                31501+104*(s-392)
              else
                if s<399 then
                  32022+105*(s-397)
                else
                  if s<400 then
                    32232
                  else
                    32337+106*(s-400)
          else
            if s<411 then
              if s<406 then
                if s<404 then
                  32549+106*(s-402)
                else
                  32761+107*(s-404)
              else
                if s<408 then
                  32975+107*(s-406)
                else
                  33189+108*(s-408)
            else
              if s<416 then
                if s<413 then
                  33513+108*(s-411)
                else
                  33730+109*(s-413)
              else
                34057+110*(s-416)
        else
          if s<440 then
            if s<430 then
              if s<425 then
                34608+111*(s-421)
              else
                if s<427 then
                  35053+112*(s-425)
                else
                  if s<428 then
                    35277
                  else
                    35389+113*(s-428)
            else
              if s<435 then
                if s<432 then
                  35615+113*(s-430)
                else
                  35841+114*(s-432)
              else
                if s<437 then
                  36183+114*(s-435)
                else
                  36412+115*(s-437)
          else
            if s<450 then
              if s<445 then
                36757+116*(s-440)
              else
                if s<447 then
                  37338+117*(s-445)
                else
                  if s<448 then
                    37572
                  else
                    37689+118*(s-448)
            else
              if s<455 then
                if s<452 then
                  37925+118*(s-450)
                else
                  38161+119*(s-452)
              else
                if s<457 then
                  38518+119*(s-455)
                else
                  38757+120*(s-457)
    else
      if s<537 then
        if s<498 then
          if s<479 then
            if s<469 then
              if s<464 then
                39117+121*(s-460)
              else
                39601+122*(s-464)
            else
              if s<474 then
                if s<471 then
                  40212+123*(s-469)
                else
                  if s<472 then
                    40458
                  else
                    40581+124*(s-472)
              else
                if s<476 then
                  40829+124*(s-474)
                else
                  41077+125*(s-476)
          else
            if s<488 then
              if s<483 then
                if s<481 then
                  41452+125*(s-479)
                else
                  41703+126*(s-481)
              else
                if s<485 then
                  41955+126*(s-483)
                else
                  42208+127*(s-485)
            else
              if s<493 then
                42589+128*(s-488)
              else
                if s<495 then
                  43230+129*(s-493)
                else
                  if s<496 then
                    43488
                  else
                    43617+130*(s-496)
        else
          if s<517 then
            if s<507 then
              if s<502 then
                if s<500 then
                  43877+130*(s-498)
                else
                  44137+131*(s-500)
              else
                if s<504 then
                  44399+131*(s-502)
                else
                  44661+132*(s-504)
            else
              if s<512 then
                if s<509 then
                  45057+132*(s-507)
                else
                  45322+133*(s-509)
              else
                45721+134*(s-512)
          else
            if s<527 then
              if s<522 then
                if s<519 then
                  46392+135*(s-517)
                else
                  if s<520 then
                    46662
                  else
                    46797+136*(s-520)
              else
                if s<524 then
                  47069+136*(s-522)
                else
                  47341+137*(s-524)
            else
              if s<532 then
                if s<529 then
                  47752+137*(s-527)
                else
                  48027+138*(s-529)
              else
                48441+139*(s-532)
      else
        if s<575 then
          if s<556 then
            if s<546 then
              if s<541 then
                49137+140*(s-537)
              else
                if s<543 then
                  49698+141*(s-541)
                else
                  if s<544 then
                    49980
                  else
                    50121+142*(s-544)
            else
              if s<551 then
                if s<548 then
                  50405+142*(s-546)
                else
                  50689+143*(s-548)
              else
                if s<553 then
                  51118+143*(s-551)
                else
                  51405+144*(s-553)
          else
            if s<565 then
              if s<560 then
                51837+145*(s-556)
              else
                52417+146*(s-560)
            else
              if s<570 then
                if s<567 then
                  53148+147*(s-565)
                else
                  if s<568 then
                    53442
                  else
                    53589+152*(s-568)
              else
                if s<572 then
                  53901+160*(s-570)
                else
                  54221+161*(s-572)
        else
          if s<594 then
            if s<584 then
              if s<579 then
                if s<577 then
                  54704+161*(s-575)
                else
                  55027+161*(s-577)
              else
                if s<581 then
                  55350+163*(s-579)
                else
                  55675+163*(s-581)
            else
              if s<589 then
                if s<586 then
                  56164+163*(s-584)
                else
                  56491+164*(s-586)
              else
                if s<591 then
                  56983+165*(s-589)
                else
                  if s<592 then
                    57312
                  else
                    57477+166*(s-592)
          else
            if s<604 then
              if s<599 then
                57808+166*(s-594)
              else
                if s<601 then
                  58639+167*(s-599)
                else
                  if s<602 then
                    58973
                  else
                    59140+168*(s-602)
            else
              if s<609 then
                if s<606 then
                  59475+168*(s-604)
                else
                  if s<607 then
                    59812
                  else
                    59980+169*(s-607)
              else
                if s<611 then
                  60318+169*(s-609)
                else
                  60656+170*(s-611)

private theorem slice_0 :
    FiniteBooleanRows.slice 614 32 (row 77 values) 0=true := by decide +kernel

private theorem slice_1 :
    FiniteBooleanRows.slice 614 32 (row 77 values) 1=true := by decide +kernel

private theorem slice_2 :
    FiniteBooleanRows.slice 614 32 (row 77 values) 2=true := by decide +kernel

private theorem slice_3 :
    FiniteBooleanRows.slice 614 32 (row 77 values) 3=true := by decide +kernel

private theorem slice_4 :
    FiniteBooleanRows.slice 614 32 (row 77 values) 4=true := by decide +kernel

private theorem slice_5 :
    FiniteBooleanRows.slice 614 32 (row 77 values) 5=true := by decide +kernel

private theorem slice_6 :
    FiniteBooleanRows.slice 614 32 (row 77 values) 6=true := by decide +kernel

private theorem slice_7 :
    FiniteBooleanRows.slice 614 32 (row 77 values) 7=true := by decide +kernel

private theorem slice_8 :
    FiniteBooleanRows.slice 614 32 (row 77 values) 8=true := by decide +kernel

private theorem slice_9 :
    FiniteBooleanRows.slice 614 32 (row 77 values) 9=true := by decide +kernel

private theorem slice_10 :
    FiniteBooleanRows.slice 614 32 (row 77 values) 10=true := by decide +kernel

private theorem slice_11 :
    FiniteBooleanRows.slice 614 32 (row 77 values) 11=true := by decide +kernel

private theorem slice_12 :
    FiniteBooleanRows.slice 614 32 (row 77 values) 12=true := by decide +kernel

private theorem slice_13 :
    FiniteBooleanRows.slice 614 32 (row 77 values) 13=true := by decide +kernel

private theorem slice_14 :
    FiniteBooleanRows.slice 614 32 (row 77 values) 14=true := by decide +kernel

private theorem slice_15 :
    FiniteBooleanRows.slice 614 32 (row 77 values) 15=true := by decide +kernel

private theorem slice_16 :
    FiniteBooleanRows.slice 614 32 (row 77 values) 16=true := by decide +kernel

private theorem slice_17 :
    FiniteBooleanRows.slice 614 32 (row 77 values) 17=true := by decide +kernel

private theorem slice_18 :
    FiniteBooleanRows.slice 614 32 (row 77 values) 18=true := by decide +kernel

private theorem slice_19 :
    FiniteBooleanRows.slice 614 32 (row 77 values) 19=true := by decide +kernel

private theorem rows : (List.range (order 77+1)).all (row 77 values)=true := by
  apply FiniteBooleanRows.of_slices (width := 32) (by decide)
  intro i within
  change i<20 at within
  have possible : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14
    ∨ i=15 ∨ i=16 ∨ i=17 ∨ i=18 ∨ i=19 := by omega
  rcases possible with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl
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

theorem profile : Nonempty (Profile 77) :=
  profile_from_rows 77 values rows (by decide +kernel)

#print axioms profile

end Erdos556External.Even47ProfileData77
