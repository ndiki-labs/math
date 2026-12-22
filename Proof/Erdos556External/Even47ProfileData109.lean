module
import all Erdos556External.Even47ProfileWitness
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini. Private profile certificate for the half-length 109. -/
namespace Erdos556External.Even47ProfileData109

open Erdos556External.Even47Numerics
open Erdos556External.Even47ProfileWitness
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def values (s : Nat) : Nat :=
  if s<435 then
    if s<217 then
      if s<108 then
        if s<54 then
          if s<27 then
            if s<13 then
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
                  if s<11 then
                    36+9*(s-9)
                  else
                    55+11*(s-11)
            else
              if s<20 then
                if s<16 then
                  if s<14 then
                    78
                  else
                    91+14*(s-14)
                else
                  if s<18 then
                    120+16*(s-16)
                  else
                    153+18*(s-18)
              else
                if s<23 then
                  if s<21 then
                    190
                  else
                    210+21*(s-21)
                else
                  if s<25 then
                    253+23*(s-23)
                  else
                    300+25*(s-25)
          else
            if s<40 then
              if s<33 then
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
                if s<36 then
                  if s<34 then
                    528
                  else
                    561+34*(s-34)
                else
                  if s<38 then
                    630+36*(s-36)
                  else
                    703+38*(s-38)
            else
              if s<47 then
                if s<43 then
                  if s<41 then
                    780
                  else
                    820+41*(s-41)
                else
                  if s<45 then
                    903+43*(s-43)
                  else
                    990+45*(s-45)
              else
                if s<50 then
                  if s<48 then
                    1081
                  else
                    1128+48*(s-48)
                else
                  if s<52 then
                    1225+50*(s-50)
                  else
                    1326+52*(s-52)
        else
          if s<81 then
            if s<67 then
              if s<60 then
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
                if s<63 then
                  if s<61 then
                    1770
                  else
                    1830+61*(s-61)
                else
                  if s<65 then
                    1953+63*(s-63)
                  else
                    2080+65*(s-65)
            else
              if s<74 then
                if s<70 then
                  if s<68 then
                    2211
                  else
                    2278+68*(s-68)
                else
                  if s<72 then
                    2415+70*(s-70)
                  else
                    2556+72*(s-72)
              else
                if s<77 then
                  if s<75 then
                    2701
                  else
                    2775+75*(s-75)
                else
                  if s<79 then
                    2926+77*(s-77)
                  else
                    3081+79*(s-79)
          else
            if s<94 then
              if s<87 then
                if s<84 then
                  if s<82 then
                    3240
                  else
                    3321+82*(s-82)
                else
                  if s<85 then
                    3486
                  else
                    3570+85*(s-85)
              else
                if s<90 then
                  if s<88 then
                    3741
                  else
                    3828+88*(s-88)
                else
                  if s<92 then
                    4005+90*(s-90)
                  else
                    4186+92*(s-92)
            else
              if s<101 then
                if s<97 then
                  if s<95 then
                    4371
                  else
                    4465+95*(s-95)
                else
                  if s<99 then
                    4656+97*(s-97)
                  else
                    4851+99*(s-99)
              else
                if s<104 then
                  if s<102 then
                    5050
                  else
                    5151+102*(s-102)
                else
                  if s<106 then
                    5356+104*(s-104)
                  else
                    5565+106*(s-106)
      else
        if s<162 then
          if s<135 then
            if s<121 then
              if s<114 then
                if s<111 then
                  if s<109 then
                    5778
                  else
                    5886+109*(s-109)
                else
                  if s<112 then
                    6105
                  else
                    6216+112*(s-112)
              else
                if s<117 then
                  if s<115 then
                    6441
                  else
                    6555+115*(s-115)
                else
                  if s<119 then
                    6786+117*(s-117)
                  else
                    7021+119*(s-119)
            else
              if s<128 then
                if s<124 then
                  if s<122 then
                    7260
                  else
                    7381+122*(s-122)
                else
                  if s<126 then
                    7626+124*(s-124)
                  else
                    7875+126*(s-126)
              else
                if s<131 then
                  if s<129 then
                    8128
                  else
                    8256+129*(s-129)
                else
                  if s<133 then
                    8515+131*(s-131)
                  else
                    8778+133*(s-133)
          else
            if s<148 then
              if s<141 then
                if s<138 then
                  if s<136 then
                    9045
                  else
                    9180+136*(s-136)
                else
                  if s<139 then
                    9453
                  else
                    9591+139*(s-139)
              else
                if s<144 then
                  if s<142 then
                    9870
                  else
                    10011+142*(s-142)
                else
                  if s<146 then
                    10296+144*(s-144)
                  else
                    10585+146*(s-146)
            else
              if s<155 then
                if s<151 then
                  if s<149 then
                    10878
                  else
                    11026+149*(s-149)
                else
                  if s<153 then
                    11325+151*(s-151)
                  else
                    11628+153*(s-153)
              else
                if s<158 then
                  if s<156 then
                    11935
                  else
                    12090+156*(s-156)
                else
                  if s<160 then
                    12403+158*(s-158)
                  else
                    12720+160*(s-160)
        else
          if s<189 then
            if s<175 then
              if s<168 then
                if s<165 then
                  if s<163 then
                    13041
                  else
                    13203+163*(s-163)
                else
                  if s<166 then
                    13530
                  else
                    13695+166*(s-166)
              else
                if s<171 then
                  if s<169 then
                    14028
                  else
                    14196+169*(s-169)
                else
                  if s<173 then
                    14535+171*(s-171)
                  else
                    14878+173*(s-173)
            else
              if s<182 then
                if s<178 then
                  if s<176 then
                    15225
                  else
                    15400+176*(s-176)
                else
                  if s<180 then
                    15753+178*(s-178)
                  else
                    16110+180*(s-180)
              else
                if s<185 then
                  if s<183 then
                    16471
                  else
                    16653+183*(s-183)
                else
                  if s<187 then
                    17020+185*(s-185)
                  else
                    17391+187*(s-187)
          else
            if s<203 then
              if s<196 then
                if s<192 then
                  if s<190 then
                    17766
                  else
                    17955+190*(s-190)
                else
                  if s<194 then
                    18336+192*(s-192)
                  else
                    18721+194*(s-194)
              else
                if s<199 then
                  if s<197 then
                    19110
                  else
                    19306+197*(s-197)
                else
                  if s<201 then
                    19701+199*(s-199)
                  else
                    20100+201*(s-201)
            else
              if s<210 then
                if s<206 then
                  if s<204 then
                    20503
                  else
                    20706+204*(s-204)
                else
                  if s<208 then
                    21115+206*(s-206)
                  else
                    21528+208*(s-208)
              else
                if s<213 then
                  if s<211 then
                    21945
                  else
                    22155+211*(s-211)
                else
                  if s<215 then
                    22578+213*(s-213)
                  else
                    23005+215*(s-215)
    else
      if s<326 then
        if s<271 then
          if s<244 then
            if s<230 then
              if s<223 then
                if s<220 then
                  if s<218 then
                    23436
                  else
                    23437+2*(s-218)
                else
                  if s<221 then
                    23442
                  else
                    23446+5*(s-221)
              else
                if s<226 then
                  if s<224 then
                    23457
                  else
                    23464+8*(s-224)
                else
                  if s<228 then
                    23481+10*(s-226)
                  else
                    23502+12*(s-228)
            else
              if s<237 then
                if s<233 then
                  if s<231 then
                    23527
                  else
                    23541+15*(s-231)
                else
                  if s<235 then
                    23572+17*(s-233)
                  else
                    23607+19*(s-235)
              else
                if s<240 then
                  if s<238 then
                    23646
                  else
                    23667+22*(s-238)
                else
                  if s<242 then
                    23712+24*(s-240)
                  else
                    23761+26*(s-242)
          else
            if s<257 then
              if s<250 then
                if s<247 then
                  if s<245 then
                    23814
                  else
                    23842+29*(s-245)
                else
                  if s<248 then
                    23901
                  else
                    23932+32*(s-248)
              else
                if s<253 then
                  if s<251 then
                    23997
                  else
                    24031+35*(s-251)
                else
                  if s<255 then
                    24102+37*(s-253)
                  else
                    24177+39*(s-255)
            else
              if s<264 then
                if s<260 then
                  if s<258 then
                    24256
                  else
                    24297+42*(s-258)
                else
                  if s<262 then
                    24382+44*(s-260)
                  else
                    24471+46*(s-262)
              else
                if s<267 then
                  if s<265 then
                    24564
                  else
                    24612+49*(s-265)
                else
                  if s<269 then
                    24711+51*(s-267)
                  else
                    24814+53*(s-269)
        else
          if s<298 then
            if s<284 then
              if s<277 then
                if s<274 then
                  if s<272 then
                    24921
                  else
                    24976+56*(s-272)
                else
                  if s<275 then
                    25089
                  else
                    25147+59*(s-275)
              else
                if s<280 then
                  if s<278 then
                    25266
                  else
                    25327+62*(s-278)
                else
                  if s<282 then
                    25452+64*(s-280)
                  else
                    25581+66*(s-282)
            else
              if s<291 then
                if s<287 then
                  if s<285 then
                    25714
                  else
                    25782+69*(s-285)
                else
                  if s<289 then
                    25921+71*(s-287)
                  else
                    26064+73*(s-289)
              else
                if s<294 then
                  if s<292 then
                    26211
                  else
                    26286+76*(s-292)
                else
                  if s<296 then
                    26439+78*(s-294)
                  else
                    26596+80*(s-296)
          else
            if s<312 then
              if s<305 then
                if s<301 then
                  if s<299 then
                    26757
                  else
                    26839+83*(s-299)
                else
                  if s<303 then
                    27006+85*(s-301)
                  else
                    27177+87*(s-303)
              else
                if s<308 then
                  if s<306 then
                    27352
                  else
                    27441+90*(s-306)
                else
                  if s<310 then
                    27622+92*(s-308)
                  else
                    27807+94*(s-310)
            else
              if s<319 then
                if s<315 then
                  if s<313 then
                    27996
                  else
                    28092+97*(s-313)
                else
                  if s<317 then
                    28287+99*(s-315)
                  else
                    28486+101*(s-317)
              else
                if s<322 then
                  if s<320 then
                    28689
                  else
                    28792+104*(s-320)
                else
                  if s<324 then
                    29001+106*(s-322)
                  else
                    29214+108*(s-324)
      else
        if s<380 then
          if s<353 then
            if s<339 then
              if s<332 then
                if s<329 then
                  if s<327 then
                    29431
                  else
                    29541+111*(s-327)
                else
                  if s<330 then
                    29764
                  else
                    29877+114*(s-330)
              else
                if s<335 then
                  if s<333 then
                    30106
                  else
                    30222+117*(s-333)
                else
                  if s<337 then
                    30457+119*(s-335)
                  else
                    30696+121*(s-337)
            else
              if s<346 then
                if s<342 then
                  if s<340 then
                    30939
                  else
                    31062+124*(s-340)
                else
                  if s<344 then
                    31311+126*(s-342)
                  else
                    31564+128*(s-344)
              else
                if s<349 then
                  if s<347 then
                    31821
                  else
                    31951+131*(s-347)
                else
                  if s<351 then
                    32214+133*(s-349)
                  else
                    32481+135*(s-351)
          else
            if s<366 then
              if s<359 then
                if s<356 then
                  if s<354 then
                    32752
                  else
                    32889+138*(s-354)
                else
                  if s<357 then
                    33166
                  else
                    33306+141*(s-357)
              else
                if s<362 then
                  if s<360 then
                    33589
                  else
                    33732+144*(s-360)
                else
                  if s<364 then
                    34021+146*(s-362)
                  else
                    34314+148*(s-364)
            else
              if s<373 then
                if s<369 then
                  if s<367 then
                    34611
                  else
                    34761+151*(s-367)
                else
                  if s<371 then
                    35064+153*(s-369)
                  else
                    35371+155*(s-371)
              else
                if s<376 then
                  if s<374 then
                    35682
                  else
                    35839+158*(s-374)
                else
                  if s<378 then
                    36156+160*(s-376)
                  else
                    36477+162*(s-378)
        else
          if s<407 then
            if s<393 then
              if s<386 then
                if s<383 then
                  if s<381 then
                    36802
                  else
                    36966+165*(s-381)
                else
                  if s<384 then
                    37297
                  else
                    37464+168*(s-384)
              else
                if s<389 then
                  if s<387 then
                    37801
                  else
                    37971+171*(s-387)
                else
                  if s<391 then
                    38314+173*(s-389)
                  else
                    38661+175*(s-391)
            else
              if s<400 then
                if s<396 then
                  if s<394 then
                    39012
                  else
                    39189+178*(s-394)
                else
                  if s<398 then
                    39546+180*(s-396)
                  else
                    39907+182*(s-398)
              else
                if s<403 then
                  if s<401 then
                    40272
                  else
                    40456+185*(s-401)
                else
                  if s<405 then
                    40827+187*(s-403)
                  else
                    41202+189*(s-405)
          else
            if s<421 then
              if s<414 then
                if s<410 then
                  if s<408 then
                    41581
                  else
                    41772+192*(s-408)
                else
                  if s<412 then
                    42157+194*(s-410)
                  else
                    42546+196*(s-412)
              else
                if s<417 then
                  if s<415 then
                    42939
                  else
                    43137+199*(s-415)
                else
                  if s<419 then
                    43536+201*(s-417)
                  else
                    43939+203*(s-419)
            else
              if s<428 then
                if s<424 then
                  if s<422 then
                    44346
                  else
                    44551+206*(s-422)
                else
                  if s<426 then
                    44964+208*(s-424)
                  else
                    45381+210*(s-426)
              else
                if s<431 then
                  if s<429 then
                    45802
                  else
                    46014+213*(s-429)
                else
                  if s<433 then
                    46441+215*(s-431)
                  else
                    46872+217*(s-433)
  else
    if s<652 then
      if s<543 then
        if s<489 then
          if s<462 then
            if s<448 then
              if s<441 then
                if s<438 then
                  if s<436 then
                    47223
                  else
                    47337+115*(s-436)
                else
                  47567+115*(s-438)
              else
                if s<444 then
                  47913+116*(s-441)
                else
                  48261+117*(s-444)
            else
              if s<455 then
                if s<451 then
                  48729+118*(s-448)
                else
                  if s<453 then
                    49083+118*(s-451)
                  else
                    49320+119*(s-453)
              else
                if s<458 then
                  if s<456 then
                    49558
                  else
                    49677+120*(s-456)
                else
                  if s<460 then
                    49917+120*(s-458)
                  else
                    50157+121*(s-460)
          else
            if s<475 then
              if s<468 then
                if s<465 then
                  50399+121*(s-462)
                else
                  50763+122*(s-465)
              else
                if s<471 then
                  51129+123*(s-468)
                else
                  if s<473 then
                    51498+123*(s-471)
                  else
                    51745+124*(s-473)
            else
              if s<482 then
                if s<478 then
                  if s<476 then
                    51993
                  else
                    52117+125*(s-476)
                else
                  if s<480 then
                    52367+125*(s-478)
                  else
                    52617+126*(s-480)
              else
                if s<485 then
                  52869+126*(s-482)
                else
                  53248+127*(s-485)
        else
          if s<516 then
            if s<502 then
              if s<495 then
                if s<492 then
                  53757+128*(s-489)
                else
                  54141+129*(s-492)
              else
                if s<498 then
                  if s<496 then
                    54528
                  else
                    54657+130*(s-496)
                else
                  if s<500 then
                    54917+130*(s-498)
                  else
                    55177+131*(s-500)
            else
              if s<509 then
                if s<505 then
                  55439+131*(s-502)
                else
                  55833+132*(s-505)
              else
                if s<512 then
                  56362+133*(s-509)
                else
                  56761+134*(s-512)
          else
            if s<529 then
              if s<522 then
                if s<519 then
                  57297+135*(s-516)
                else
                  if s<520 then
                    57702
                  else
                    57837+136*(s-520)
              else
                if s<525 then
                  58109+136*(s-522)
                else
                  58518+137*(s-525)
            else
              if s<536 then
                if s<532 then
                  59067+138*(s-529)
                else
                  59481+139*(s-532)
              else
                if s<539 then
                  60037+140*(s-536)
                else
                  if s<541 then
                    60457+140*(s-539)
                  else
                    60738+141*(s-541)
      else
        if s<597 then
          if s<570 then
            if s<556 then
              if s<549 then
                if s<546 then
                  if s<544 then
                    61020
                  else
                    61161+142*(s-544)
                else
                  61445+142*(s-546)
              else
                if s<552 then
                  61872+143*(s-549)
                else
                  62301+144*(s-552)
            else
              if s<563 then
                if s<559 then
                  62877+145*(s-556)
                else
                  if s<561 then
                    63312+145*(s-559)
                  else
                    63603+146*(s-561)
              else
                if s<566 then
                  if s<564 then
                    63895
                  else
                    64041+147*(s-564)
                else
                  if s<568 then
                    64335+147*(s-566)
                  else
                    64629+148*(s-568)
          else
            if s<583 then
              if s<576 then
                if s<573 then
                  64925+148*(s-570)
                else
                  65370+149*(s-573)
              else
                if s<579 then
                  65817+150*(s-576)
                else
                  if s<581 then
                    66267+150*(s-579)
                  else
                    66568+151*(s-581)
            else
              if s<590 then
                if s<586 then
                  if s<584 then
                    66870
                  else
                    67021+152*(s-584)
                else
                  if s<588 then
                    67325+152*(s-586)
                  else
                    67629+153*(s-588)
              else
                if s<593 then
                  67935+153*(s-590)
                else
                  68395+154*(s-593)
        else
          if s<624 then
            if s<610 then
              if s<603 then
                if s<600 then
                  69012+155*(s-597)
                else
                  69477+156*(s-600)
              else
                if s<606 then
                  if s<604 then
                    69945
                  else
                    70101+157*(s-604)
                else
                  if s<608 then
                    70415+157*(s-606)
                  else
                    70729+158*(s-608)
            else
              if s<617 then
                if s<613 then
                  71045+158*(s-610)
                else
                  71520+159*(s-613)
              else
                if s<620 then
                  72157+160*(s-617)
                else
                  72637+161*(s-620)
          else
            if s<638 then
              if s<631 then
                if s<627 then
                  73281+162*(s-624)
                else
                  if s<629 then
                    73767+162*(s-627)
                  else
                    74092+163*(s-629)
              else
                if s<634 then
                  if s<632 then
                    74418
                  else
                    74581+164*(s-632)
                else
                  if s<636 then
                    74909+164*(s-634)
                  else
                    75237+165*(s-636)
            else
              if s<645 then
                if s<641 then
                  75567+165*(s-638)
                else
                  76063+166*(s-641)
              else
                if s<648 then
                  76728+167*(s-645)
                else
                  77229+168*(s-648)
    else
      if s<761 then
        if s<706 then
          if s<679 then
            if s<665 then
              if s<658 then
                if s<655 then
                  77901+169*(s-652)
                else
                  if s<656 then
                    78408
                  else
                    78577+170*(s-656)
              else
                if s<661 then
                  78917+170*(s-658)
                else
                  79428+171*(s-661)
            else
              if s<672 then
                if s<668 then
                  80113+172*(s-665)
                else
                  80629+173*(s-668)
              else
                if s<675 then
                  81321+174*(s-672)
                else
                  if s<677 then
                    81843+174*(s-675)
                  else
                    82192+175*(s-677)
          else
            if s<692 then
              if s<685 then
                if s<682 then
                  if s<680 then
                    82542
                  else
                    82717+176*(s-680)
                else
                  83069+176*(s-682)
              else
                if s<688 then
                  83598+177*(s-685)
                else
                  84129+178*(s-688)
            else
              if s<699 then
                if s<695 then
                  84841+179*(s-692)
                else
                  if s<697 then
                    85378+179*(s-695)
                  else
                    85737+180*(s-697)
              else
                if s<702 then
                  if s<700 then
                    86097
                  else
                    86277+181*(s-700)
                else
                  if s<704 then
                    86639+181*(s-702)
                  else
                    87001+182*(s-704)
        else
          if s<733 then
            if s<719 then
              if s<712 then
                if s<709 then
                  87365+182*(s-706)
                else
                  87912+183*(s-709)
              else
                if s<715 then
                  88461+184*(s-712)
                else
                  if s<717 then
                    89013+184*(s-715)
                  else
                    89382+185*(s-717)
            else
              if s<726 then
                if s<722 then
                  if s<720 then
                    89752
                  else
                    89937+186*(s-720)
                else
                  if s<724 then
                    90309+186*(s-722)
                  else
                    90681+187*(s-724)
              else
                if s<729 then
                  91055+187*(s-726)
                else
                  91617+188*(s-729)
          else
            if s<747 then
              if s<740 then
                if s<736 then
                  92370+189*(s-733)
                else
                  92937+190*(s-736)
              else
                if s<743 then
                  93697+191*(s-740)
                else
                  if s<745 then
                    94270+191*(s-743)
                  else
                    94653+192*(s-745)
            else
              if s<754 then
                if s<750 then
                  if s<748 then
                    95037
                  else
                    95229+193*(s-748)
                else
                  if s<752 then
                    95615+193*(s-750)
                  else
                    96015+214*(s-752)
              else
                if s<757 then
                  if s<755 then
                    96443
                  else
                    96658+214*(s-755)
                else
                  if s<759 then
                    97087+216*(s-757)
                  else
                    97518+216*(s-759)
      else
        if s<815 then
          if s<788 then
            if s<774 then
              if s<767 then
                if s<764 then
                  97950+216*(s-761)
                else
                  if s<765 then
                    98599
                  else
                    98815+217*(s-765)
              else
                if s<770 then
                  if s<768 then
                    99250
                  else
                    99467+218*(s-768)
                else
                  if s<772 then
                    99903+218*(s-770)
                  else
                    100340+218*(s-772)
            else
              if s<781 then
                if s<777 then
                  if s<775 then
                    100777
                  else
                    100996+220*(s-775)
                else
                  101435+220*(s-777)
              else
                if s<784 then
                  if s<782 then
                    102316
                  else
                    102536+221*(s-782)
                else
                  if s<786 then
                    102979+221*(s-784)
                  else
                    103422+221*(s-786)
          else
            if s<801 then
              if s<794 then
                if s<791 then
                  103866+222*(s-788)
                else
                  104533+223*(s-791)
              else
                if s<797 then
                  105203+224*(s-794)
                else
                  if s<799 then
                    105875+224*(s-797)
                  else
                    106324+225*(s-799)
            else
              if s<808 then
                if s<804 then
                  if s<802 then
                    106774
                  else
                    106999+226*(s-802)
                else
                  if s<806 then
                    107450+226*(s-804)
                  else
                    107902+227*(s-806)
              else
                if s<811 then
                  108356+227*(s-808)
                else
                  if s<813 then
                    109037+228*(s-811)
                  else
                    109492+229*(s-813)
        else
          if s<842 then
            if s<828 then
              if s<821 then
                if s<818 then
                  if s<816 then
                    109949
                  else
                    110177+229*(s-816)
                else
                  if s<819 then
                    110635
                  else
                    110864+230*(s-819)
              else
                if s<824 then
                  111323+230*(s-821)
                else
                  if s<826 then
                    112014+230*(s-824)
                  else
                    112475+231*(s-826)
            else
              if s<835 then
                if s<831 then
                  112937+232*(s-828)
                else
                  if s<833 then
                    113633+232*(s-831)
                  else
                    114097+233*(s-833)
              else
                if s<838 then
                  114563+233*(s-835)
                else
                  115263+234*(s-838)
          else
            if s<856 then
              if s<849 then
                if s<845 then
                  116199+235*(s-842)
                else
                  if s<847 then
                    116904+236*(s-845)
                  else
                    117375+236*(s-847)
              else
                if s<852 then
                  if s<850 then
                    117847
                  else
                    118084+236*(s-850)
                else
                  if s<854 then
                    118557+237*(s-852)
                  else
                    119031+238*(s-854)
            else
              if s<863 then
                if s<859 then
                  119506+238*(s-856)
                else
                  if s<861 then
                    120221+238*(s-859)
                  else
                    120698+239*(s-861)
              else
                if s<866 then
                  if s<864 then
                    121177
                  else
                    121416+240*(s-864)
                else
                  if s<868 then
                    121896+240*(s-866)
                  else
                    122377+240*(s-868)

private theorem slice_0 :
    FiniteBooleanRows.slice 870 32 (row 109 values) 0=true := by decide +kernel

private theorem slice_1 :
    FiniteBooleanRows.slice 870 32 (row 109 values) 1=true := by decide +kernel

private theorem slice_2 :
    FiniteBooleanRows.slice 870 32 (row 109 values) 2=true := by decide +kernel

private theorem slice_3 :
    FiniteBooleanRows.slice 870 32 (row 109 values) 3=true := by decide +kernel

private theorem slice_4 :
    FiniteBooleanRows.slice 870 32 (row 109 values) 4=true := by decide +kernel

private theorem slice_5 :
    FiniteBooleanRows.slice 870 32 (row 109 values) 5=true := by decide +kernel

private theorem slice_6 :
    FiniteBooleanRows.slice 870 32 (row 109 values) 6=true := by decide +kernel

private theorem slice_7 :
    FiniteBooleanRows.slice 870 32 (row 109 values) 7=true := by decide +kernel

private theorem slice_8 :
    FiniteBooleanRows.slice 870 32 (row 109 values) 8=true := by decide +kernel

private theorem slice_9 :
    FiniteBooleanRows.slice 870 32 (row 109 values) 9=true := by decide +kernel

private theorem slice_10 :
    FiniteBooleanRows.slice 870 32 (row 109 values) 10=true := by decide +kernel

private theorem slice_11 :
    FiniteBooleanRows.slice 870 32 (row 109 values) 11=true := by decide +kernel

private theorem slice_12 :
    FiniteBooleanRows.slice 870 32 (row 109 values) 12=true := by decide +kernel

private theorem slice_13 :
    FiniteBooleanRows.slice 870 32 (row 109 values) 13=true := by decide +kernel

private theorem slice_14 :
    FiniteBooleanRows.slice 870 32 (row 109 values) 14=true := by decide +kernel

private theorem slice_15 :
    FiniteBooleanRows.slice 870 32 (row 109 values) 15=true := by decide +kernel

private theorem slice_16 :
    FiniteBooleanRows.slice 870 32 (row 109 values) 16=true := by decide +kernel

private theorem slice_17 :
    FiniteBooleanRows.slice 870 32 (row 109 values) 17=true := by decide +kernel

private theorem slice_18 :
    FiniteBooleanRows.slice 870 32 (row 109 values) 18=true := by decide +kernel

private theorem slice_19 :
    FiniteBooleanRows.slice 870 32 (row 109 values) 19=true := by decide +kernel

private theorem slice_20 :
    FiniteBooleanRows.slice 870 32 (row 109 values) 20=true := by decide +kernel

private theorem slice_21 :
    FiniteBooleanRows.slice 870 32 (row 109 values) 21=true := by decide +kernel

private theorem slice_22 :
    FiniteBooleanRows.slice 870 32 (row 109 values) 22=true := by decide +kernel

private theorem slice_23 :
    FiniteBooleanRows.slice 870 32 (row 109 values) 23=true := by decide +kernel

private theorem slice_24 :
    FiniteBooleanRows.slice 870 32 (row 109 values) 24=true := by decide +kernel

private theorem slice_25 :
    FiniteBooleanRows.slice 870 32 (row 109 values) 25=true := by decide +kernel

private theorem slice_26 :
    FiniteBooleanRows.slice 870 32 (row 109 values) 26=true := by decide +kernel

private theorem slice_27 :
    FiniteBooleanRows.slice 870 32 (row 109 values) 27=true := by decide +kernel

private theorem rows : (List.range (order 109+1)).all (row 109 values)=true := by
  apply FiniteBooleanRows.of_slices (width := 32) (by decide)
  intro i within
  change i<28 at within
  have possible : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14
    ∨ i=15 ∨ i=16 ∨ i=17 ∨ i=18 ∨ i=19 ∨ i=20 ∨ i=21 ∨ i=22 ∨ i=23 ∨ i=24 ∨ i=25 ∨ i=26 ∨ i=27 := by omega
  rcases possible with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

theorem profile : Nonempty (Profile 109) :=
  profile_from_rows 109 values rows (by decide +kernel)

#print axioms profile

end Erdos556External.Even47ProfileData109
