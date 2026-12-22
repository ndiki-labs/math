module
import all Erdos556External.Even47ProfileWitness
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini. Private profile certificate for the half-length 99. -/
namespace Erdos556External.Even47ProfileData99

open Erdos556External.Even47Numerics
open Erdos556External.Even47ProfileWitness
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def values (s : Nat) : Nat :=
  if s<395 then
    if s<197 then
      if s<98 then
        if s<49 then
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
                  if s<47 then
                    990+45*(s-45)
                  else
                    1081+47*(s-47)
        else
          if s<73 then
            if s<61 then
              if s<55 then
                if s<52 then
                  if s<50 then
                    1176
                  else
                    1225+50*(s-50)
                else
                  if s<53 then
                    1326
                  else
                    1378+53*(s-53)
              else
                if s<58 then
                  if s<56 then
                    1485
                  else
                    1540+56*(s-56)
                else
                  if s<59 then
                    1653
                  else
                    1711+59*(s-59)
            else
              if s<67 then
                if s<64 then
                  if s<62 then
                    1830
                  else
                    1891+62*(s-62)
                else
                  if s<65 then
                    2016
                  else
                    2080+65*(s-65)
              else
                if s<70 then
                  if s<68 then
                    2211
                  else
                    2278+68*(s-68)
                else
                  if s<71 then
                    2415
                  else
                    2485+71*(s-71)
          else
            if s<85 then
              if s<79 then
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
              if s<91 then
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
        if s<147 then
          if s<122 then
            if s<110 then
              if s<104 then
                if s<101 then
                  if s<99 then
                    4753
                  else
                    4851+99*(s-99)
                else
                  if s<102 then
                    5050
                  else
                    5151+102*(s-102)
              else
                if s<107 then
                  if s<105 then
                    5356
                  else
                    5460+105*(s-105)
                else
                  if s<108 then
                    5671
                  else
                    5778+108*(s-108)
            else
              if s<116 then
                if s<113 then
                  if s<111 then
                    5995
                  else
                    6105+111*(s-111)
                else
                  if s<114 then
                    6328
                  else
                    6441+114*(s-114)
              else
                if s<119 then
                  if s<117 then
                    6670
                  else
                    6786+117*(s-117)
                else
                  if s<120 then
                    7021
                  else
                    7140+120*(s-120)
          else
            if s<134 then
              if s<128 then
                if s<125 then
                  if s<123 then
                    7381
                  else
                    7503+123*(s-123)
                else
                  if s<126 then
                    7750
                  else
                    7875+126*(s-126)
              else
                if s<131 then
                  if s<129 then
                    8128
                  else
                    8256+129*(s-129)
                else
                  if s<132 then
                    8515
                  else
                    8646+132*(s-132)
            else
              if s<140 then
                if s<137 then
                  if s<135 then
                    8911
                  else
                    9045+135*(s-135)
                else
                  if s<138 then
                    9316
                  else
                    9453+138*(s-138)
              else
                if s<143 then
                  if s<141 then
                    9730
                  else
                    9870+141*(s-141)
                else
                  if s<145 then
                    10153+143*(s-143)
                  else
                    10440+145*(s-145)
        else
          if s<172 then
            if s<159 then
              if s<153 then
                if s<150 then
                  if s<148 then
                    10731
                  else
                    10878+148*(s-148)
                else
                  if s<151 then
                    11175
                  else
                    11325+151*(s-151)
              else
                if s<156 then
                  if s<154 then
                    11628
                  else
                    11781+154*(s-154)
                else
                  if s<157 then
                    12090
                  else
                    12246+157*(s-157)
            else
              if s<165 then
                if s<162 then
                  if s<160 then
                    12561
                  else
                    12720+160*(s-160)
                else
                  if s<163 then
                    13041
                  else
                    13203+163*(s-163)
              else
                if s<168 then
                  if s<166 then
                    13530
                  else
                    13695+166*(s-166)
                else
                  if s<170 then
                    14028+168*(s-168)
                  else
                    14365+170*(s-170)
          else
            if s<184 then
              if s<178 then
                if s<175 then
                  if s<173 then
                    14706
                  else
                    14878+173*(s-173)
                else
                  if s<176 then
                    15225
                  else
                    15400+176*(s-176)
              else
                if s<181 then
                  if s<179 then
                    15753
                  else
                    15931+179*(s-179)
                else
                  if s<182 then
                    16290
                  else
                    16471+182*(s-182)
            else
              if s<190 then
                if s<187 then
                  if s<185 then
                    16836
                  else
                    17020+185*(s-185)
                else
                  if s<188 then
                    17391
                  else
                    17578+188*(s-188)
              else
                if s<193 then
                  if s<191 then
                    17955
                  else
                    18145+191*(s-191)
                else
                  if s<195 then
                    18528+193*(s-193)
                  else
                    18915+195*(s-195)
    else
      if s<296 then
        if s<246 then
          if s<221 then
            if s<209 then
              if s<203 then
                if s<200 then
                  if s<198 then
                    19306
                  else
                    19307+2*(s-198)
                else
                  if s<201 then
                    19312
                  else
                    19316+5*(s-201)
              else
                if s<206 then
                  if s<204 then
                    19327
                  else
                    19334+8*(s-204)
                else
                  if s<207 then
                    19351
                  else
                    19361+11*(s-207)
            else
              if s<215 then
                if s<212 then
                  if s<210 then
                    19384
                  else
                    19397+14*(s-210)
                else
                  if s<213 then
                    19426
                  else
                    19442+17*(s-213)
              else
                if s<218 then
                  if s<216 then
                    19477
                  else
                    19496+20*(s-216)
                else
                  if s<219 then
                    19537
                  else
                    19559+23*(s-219)
          else
            if s<233 then
              if s<227 then
                if s<224 then
                  if s<222 then
                    19606
                  else
                    19631+26*(s-222)
                else
                  if s<225 then
                    19684
                  else
                    19712+29*(s-225)
              else
                if s<230 then
                  if s<228 then
                    19771
                  else
                    19802+32*(s-228)
                else
                  if s<231 then
                    19867
                  else
                    19901+35*(s-231)
            else
              if s<239 then
                if s<236 then
                  if s<234 then
                    19972
                  else
                    20009+38*(s-234)
                else
                  if s<237 then
                    20086
                  else
                    20126+41*(s-237)
              else
                if s<242 then
                  if s<240 then
                    20209
                  else
                    20252+44*(s-240)
                else
                  if s<244 then
                    20341+46*(s-242)
                  else
                    20434+48*(s-244)
        else
          if s<271 then
            if s<258 then
              if s<252 then
                if s<249 then
                  if s<247 then
                    20531
                  else
                    20581+51*(s-247)
                else
                  if s<250 then
                    20684
                  else
                    20737+54*(s-250)
              else
                if s<255 then
                  if s<253 then
                    20846
                  else
                    20902+57*(s-253)
                else
                  if s<256 then
                    21017
                  else
                    21076+60*(s-256)
            else
              if s<264 then
                if s<261 then
                  if s<259 then
                    21197
                  else
                    21259+63*(s-259)
                else
                  if s<262 then
                    21386
                  else
                    21451+66*(s-262)
              else
                if s<267 then
                  if s<265 then
                    21584
                  else
                    21652+69*(s-265)
                else
                  if s<269 then
                    21791+71*(s-267)
                  else
                    21934+73*(s-269)
          else
            if s<283 then
              if s<277 then
                if s<274 then
                  if s<272 then
                    22081
                  else
                    22156+76*(s-272)
                else
                  if s<275 then
                    22309
                  else
                    22387+79*(s-275)
              else
                if s<280 then
                  if s<278 then
                    22546
                  else
                    22627+82*(s-278)
                else
                  if s<281 then
                    22792
                  else
                    22876+85*(s-281)
            else
              if s<289 then
                if s<286 then
                  if s<284 then
                    23047
                  else
                    23134+88*(s-284)
                else
                  if s<287 then
                    23311
                  else
                    23401+91*(s-287)
              else
                if s<292 then
                  if s<290 then
                    23584
                  else
                    23677+94*(s-290)
                else
                  if s<294 then
                    23866+96*(s-292)
                  else
                    24059+98*(s-294)
      else
        if s<345 then
          if s<320 then
            if s<308 then
              if s<302 then
                if s<299 then
                  if s<297 then
                    24256
                  else
                    24356+101*(s-297)
                else
                  if s<300 then
                    24559
                  else
                    24662+104*(s-300)
              else
                if s<305 then
                  if s<303 then
                    24871
                  else
                    24977+107*(s-303)
                else
                  if s<306 then
                    25192
                  else
                    25301+110*(s-306)
            else
              if s<314 then
                if s<311 then
                  if s<309 then
                    25522
                  else
                    25634+113*(s-309)
                else
                  if s<312 then
                    25861
                  else
                    25976+116*(s-312)
              else
                if s<317 then
                  if s<315 then
                    26209
                  else
                    26327+119*(s-315)
                else
                  if s<318 then
                    26566
                  else
                    26687+122*(s-318)
          else
            if s<332 then
              if s<326 then
                if s<323 then
                  if s<321 then
                    26932
                  else
                    27056+125*(s-321)
                else
                  if s<324 then
                    27307
                  else
                    27434+128*(s-324)
              else
                if s<329 then
                  if s<327 then
                    27691
                  else
                    27821+131*(s-327)
                else
                  if s<330 then
                    28084
                  else
                    28217+134*(s-330)
            else
              if s<338 then
                if s<335 then
                  if s<333 then
                    28486
                  else
                    28622+137*(s-333)
                else
                  if s<336 then
                    28897
                  else
                    29036+140*(s-336)
              else
                if s<341 then
                  if s<339 then
                    29317
                  else
                    29459+143*(s-339)
                else
                  if s<343 then
                    29746+145*(s-341)
                  else
                    30037+147*(s-343)
        else
          if s<370 then
            if s<357 then
              if s<351 then
                if s<348 then
                  if s<346 then
                    30332
                  else
                    30481+150*(s-346)
                else
                  if s<349 then
                    30782
                  else
                    30934+153*(s-349)
              else
                if s<354 then
                  if s<352 then
                    31241
                  else
                    31396+156*(s-352)
                else
                  if s<355 then
                    31709
                  else
                    31867+159*(s-355)
            else
              if s<363 then
                if s<360 then
                  if s<358 then
                    32186
                  else
                    32347+162*(s-358)
                else
                  if s<361 then
                    32672
                  else
                    32836+165*(s-361)
              else
                if s<366 then
                  if s<364 then
                    33167
                  else
                    33334+168*(s-364)
                else
                  if s<368 then
                    33671+170*(s-366)
                  else
                    34012+172*(s-368)
          else
            if s<382 then
              if s<376 then
                if s<373 then
                  if s<371 then
                    34357
                  else
                    34531+175*(s-371)
                else
                  if s<374 then
                    34882
                  else
                    35059+178*(s-374)
              else
                if s<379 then
                  if s<377 then
                    35416
                  else
                    35596+181*(s-377)
                else
                  if s<380 then
                    35959
                  else
                    36142+184*(s-380)
            else
              if s<388 then
                if s<385 then
                  if s<383 then
                    36511
                  else
                    36697+187*(s-383)
                else
                  if s<386 then
                    37072
                  else
                    37261+190*(s-386)
              else
                if s<391 then
                  if s<389 then
                    37642
                  else
                    37834+193*(s-389)
                else
                  if s<393 then
                    38221+195*(s-391)
                  else
                    38612+197*(s-393)
  else
    if s<592 then
      if s<493 then
        if s<444 then
          if s<419 then
            if s<407 then
              if s<401 then
                if s<398 then
                  if s<396 then
                    38963
                  else
                    39067+105*(s-396)
                else
                  39277+105*(s-398)
              else
                if s<404 then
                  39593+106*(s-401)
                else
                  39911+107*(s-404)
            else
              if s<413 then
                if s<410 then
                  if s<408 then
                    40232
                  else
                    40339+108*(s-408)
                else
                  40555+108*(s-410)
              else
                if s<416 then
                  40880+109*(s-413)
                else
                  41207+110*(s-416)
          else
            if s<431 then
              if s<425 then
                if s<422 then
                  if s<420 then
                    41537
                  else
                    41647+111*(s-420)
                else
                  41869+111*(s-422)
              else
                if s<428 then
                  42203+112*(s-425)
                else
                  42539+113*(s-428)
            else
              if s<437 then
                if s<434 then
                  if s<432 then
                    42878
                  else
                    42991+114*(s-432)
                else
                  43219+114*(s-434)
              else
                if s<440 then
                  43562+115*(s-437)
                else
                  43907+116*(s-440)
        else
          if s<468 then
            if s<456 then
              if s<450 then
                if s<447 then
                  44371+117*(s-444)
                else
                  if s<448 then
                    44722
                  else
                    44839+118*(s-448)
              else
                if s<453 then
                  45075+118*(s-450)
                else
                  45430+119*(s-453)
            else
              if s<462 then
                if s<459 then
                  45787+120*(s-456)
                else
                  if s<460 then
                    46147
                  else
                    46267+121*(s-460)
              else
                if s<465 then
                  46509+121*(s-462)
                else
                  46873+122*(s-465)
          else
            if s<480 then
              if s<474 then
                if s<471 then
                  47239+123*(s-468)
                else
                  if s<472 then
                    47608
                  else
                    47731+124*(s-472)
              else
                if s<477 then
                  47979+124*(s-474)
                else
                  48352+125*(s-477)
            else
              if s<486 then
                if s<483 then
                  48727+126*(s-480)
                else
                  if s<484 then
                    49105
                  else
                    49231+127*(s-484)
              else
                if s<489 then
                  49485+127*(s-486)
                else
                  49867+128*(s-489)
      else
        if s<542 then
          if s<517 then
            if s<505 then
              if s<499 then
                if s<496 then
                  50380+129*(s-493)
                else
                  50767+130*(s-496)
              else
                if s<502 then
                  if s<500 then
                    51157
                  else
                    51287+131*(s-500)
                else
                  51549+131*(s-502)
            else
              if s<511 then
                if s<508 then
                  51943+132*(s-505)
                else
                  52339+133*(s-508)
              else
                if s<514 then
                  if s<512 then
                    52738
                  else
                    52871+134*(s-512)
                else
                  53139+134*(s-514)
          else
            if s<529 then
              if s<523 then
                if s<520 then
                  53542+135*(s-517)
                else
                  53947+136*(s-520)
              else
                if s<526 then
                  if s<524 then
                    54355
                  else
                    54491+137*(s-524)
                else
                  54765+137*(s-526)
            else
              if s<535 then
                if s<532 then
                  55177+138*(s-529)
                else
                  55591+139*(s-532)
              else
                if s<538 then
                  if s<536 then
                    56008
                  else
                    56147+140*(s-536)
                else
                  if s<540 then
                    56427+140*(s-538)
                  else
                    56707+141*(s-540)
        else
          if s<567 then
            if s<554 then
              if s<548 then
                if s<545 then
                  56989+141*(s-542)
                else
                  57413+142*(s-545)
              else
                if s<551 then
                  57839+143*(s-548)
                else
                  if s<552 then
                    58268
                  else
                    58411+144*(s-552)
            else
              if s<560 then
                if s<557 then
                  58699+144*(s-554)
                else
                  59132+145*(s-557)
              else
                if s<563 then
                  59567+146*(s-560)
                else
                  if s<565 then
                    60005+146*(s-563)
                  else
                    60298+147*(s-565)
          else
            if s<579 then
              if s<573 then
                if s<570 then
                  if s<568 then
                    60592
                  else
                    60739+148*(s-568)
                else
                  61035+148*(s-570)
              else
                if s<576 then
                  61480+149*(s-573)
                else
                  61927+150*(s-576)
            else
              if s<585 then
                if s<582 then
                  if s<580 then
                    62377
                  else
                    62527+151*(s-580)
                else
                  62829+151*(s-582)
              else
                if s<588 then
                  63283+152*(s-585)
                else
                  63739+153*(s-588)
    else
      if s<691 then
        if s<641 then
          if s<616 then
            if s<604 then
              if s<598 then
                if s<595 then
                  64351+154*(s-592)
                else
                  if s<596 then
                    64813
                  else
                    64967+155*(s-596)
              else
                if s<601 then
                  65277+155*(s-598)
                else
                  65743+156*(s-601)
            else
              if s<610 then
                if s<607 then
                  66211+157*(s-604)
                else
                  if s<608 then
                    66682
                  else
                    66839+158*(s-608)
              else
                if s<613 then
                  67155+158*(s-610)
                else
                  67630+159*(s-613)
          else
            if s<628 then
              if s<622 then
                if s<619 then
                  68107+160*(s-616)
                else
                  if s<620 then
                    68587
                  else
                    68747+161*(s-620)
              else
                if s<625 then
                  69069+161*(s-622)
                else
                  69553+162*(s-625)
            else
              if s<634 then
                if s<631 then
                  70039+163*(s-628)
                else
                  if s<632 then
                    70528
                  else
                    70691+164*(s-632)
              else
                if s<637 then
                  71019+164*(s-634)
                else
                  71512+165*(s-637)
        else
          if s<666 then
            if s<653 then
              if s<647 then
                if s<644 then
                  72173+166*(s-641)
                else
                  72671+167*(s-644)
              else
                if s<650 then
                  if s<648 then
                    73172
                  else
                    73339+168*(s-648)
                else
                  73675+168*(s-650)
            else
              if s<659 then
                if s<656 then
                  74180+169*(s-653)
                else
                  74687+170*(s-656)
              else
                if s<662 then
                  if s<660 then
                    75197
                  else
                    75367+171*(s-660)
                else
                  if s<664 then
                    75709+171*(s-662)
                  else
                    76051+172*(s-664)
          else
            if s<678 then
              if s<672 then
                if s<669 then
                  76395+172*(s-666)
                else
                  76912+173*(s-669)
              else
                if s<675 then
                  77431+174*(s-672)
                else
                  if s<676 then
                    77953
                  else
                    78127+175*(s-676)
            else
              if s<684 then
                if s<681 then
                  78477+175*(s-678)
                else
                  79003+176*(s-681)
              else
                if s<687 then
                  79531+177*(s-684)
                else
                  if s<689 then
                    80062+177*(s-687)
                  else
                    80417+178*(s-689)
      else
        if s<740 then
          if s<715 then
            if s<703 then
              if s<697 then
                if s<694 then
                  if s<692 then
                    80773
                  else
                    80951+188*(s-692)
                else
                  81336+197*(s-694)
              else
                if s<700 then
                  if s<698 then
                    81928
                  else
                    82125+198*(s-698)
                else
                  if s<701 then
                    82521
                  else
                    82720+198*(s-701)
            else
              if s<709 then
                if s<706 then
                  83117+199*(s-703)
                else
                  83715+200*(s-706)
              else
                if s<712 then
                  if s<710 then
                    84315
                  else
                    84515+201*(s-710)
                else
                  84917+201*(s-712)
          else
            if s<727 then
              if s<721 then
                if s<718 then
                  if s<716 then
                    85521
                  else
                    85722+202*(s-716)
                else
                  if s<719 then
                    86127
                  else
                    86329+203*(s-719)
              else
                if s<724 then
                  86735+203*(s-721)
                else
                  87345+204*(s-724)
            else
              if s<733 then
                if s<730 then
                  if s<728 then
                    87957
                  else
                    88162+204*(s-728)
                else
                  if s<731 then
                    88571
                  else
                    88777+205*(s-731)
              else
                if s<736 then
                  89188+206*(s-733)
                else
                  89806+207*(s-736)
        else
          if s<765 then
            if s<752 then
              if s<746 then
                if s<743 then
                  if s<741 then
                    90634
                  else
                    90842+207*(s-741)
                else
                  if s<744 then
                    91257
                  else
                    91465+209*(s-744)
              else
                if s<749 then
                  if s<747 then
                    91883
                  else
                    92091+210*(s-747)
                else
                  if s<750 then
                    92510
                  else
                    92720+209*(s-750)
            else
              if s<758 then
                if s<755 then
                  if s<753 then
                    93139
                  else
                    93350+210*(s-753)
                else
                  93771+211*(s-755)
              else
                if s<761 then
                  94404+212*(s-758)
                else
                  if s<763 then
                    95040+212*(s-761)
                  else
                    95465+213*(s-763)
          else
            if s<777 then
              if s<771 then
                if s<768 then
                  if s<766 then
                    95891
                  else
                    96104+214*(s-766)
                else
                  96531+214*(s-768)
              else
                if s<774 then
                  if s<772 then
                    97174
                  else
                    97389+214*(s-772)
                else
                  if s<775 then
                    97818
                  else
                    98034+215*(s-775)
            else
              if s<783 then
                if s<780 then
                  98465+216*(s-777)
                else
                  if s<781 then
                    99114
                  else
                    99331+216*(s-781)
              else
                if s<786 then
                  if s<784 then
                    99765
                  else
                    99982+218*(s-784)
                else
                  100418+218*(s-786)

private theorem slice_0 :
    FiniteBooleanRows.slice 790 32 (row 99 values) 0=true := by decide +kernel

private theorem slice_1 :
    FiniteBooleanRows.slice 790 32 (row 99 values) 1=true := by decide +kernel

private theorem slice_2 :
    FiniteBooleanRows.slice 790 32 (row 99 values) 2=true := by decide +kernel

private theorem slice_3 :
    FiniteBooleanRows.slice 790 32 (row 99 values) 3=true := by decide +kernel

private theorem slice_4 :
    FiniteBooleanRows.slice 790 32 (row 99 values) 4=true := by decide +kernel

private theorem slice_5 :
    FiniteBooleanRows.slice 790 32 (row 99 values) 5=true := by decide +kernel

private theorem slice_6 :
    FiniteBooleanRows.slice 790 32 (row 99 values) 6=true := by decide +kernel

private theorem slice_7 :
    FiniteBooleanRows.slice 790 32 (row 99 values) 7=true := by decide +kernel

private theorem slice_8 :
    FiniteBooleanRows.slice 790 32 (row 99 values) 8=true := by decide +kernel

private theorem slice_9 :
    FiniteBooleanRows.slice 790 32 (row 99 values) 9=true := by decide +kernel

private theorem slice_10 :
    FiniteBooleanRows.slice 790 32 (row 99 values) 10=true := by decide +kernel

private theorem slice_11 :
    FiniteBooleanRows.slice 790 32 (row 99 values) 11=true := by decide +kernel

private theorem slice_12 :
    FiniteBooleanRows.slice 790 32 (row 99 values) 12=true := by decide +kernel

private theorem slice_13 :
    FiniteBooleanRows.slice 790 32 (row 99 values) 13=true := by decide +kernel

private theorem slice_14 :
    FiniteBooleanRows.slice 790 32 (row 99 values) 14=true := by decide +kernel

private theorem slice_15 :
    FiniteBooleanRows.slice 790 32 (row 99 values) 15=true := by decide +kernel

private theorem slice_16 :
    FiniteBooleanRows.slice 790 32 (row 99 values) 16=true := by decide +kernel

private theorem slice_17 :
    FiniteBooleanRows.slice 790 32 (row 99 values) 17=true := by decide +kernel

private theorem slice_18 :
    FiniteBooleanRows.slice 790 32 (row 99 values) 18=true := by decide +kernel

private theorem slice_19 :
    FiniteBooleanRows.slice 790 32 (row 99 values) 19=true := by decide +kernel

private theorem slice_20 :
    FiniteBooleanRows.slice 790 32 (row 99 values) 20=true := by decide +kernel

private theorem slice_21 :
    FiniteBooleanRows.slice 790 32 (row 99 values) 21=true := by decide +kernel

private theorem slice_22 :
    FiniteBooleanRows.slice 790 32 (row 99 values) 22=true := by decide +kernel

private theorem slice_23 :
    FiniteBooleanRows.slice 790 32 (row 99 values) 23=true := by decide +kernel

private theorem slice_24 :
    FiniteBooleanRows.slice 790 32 (row 99 values) 24=true := by decide +kernel

private theorem rows : (List.range (order 99+1)).all (row 99 values)=true := by
  apply FiniteBooleanRows.of_slices (width := 32) (by decide)
  intro i within
  change i<25 at within
  have possible : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14
    ∨ i=15 ∨ i=16 ∨ i=17 ∨ i=18 ∨ i=19 ∨ i=20 ∨ i=21 ∨ i=22 ∨ i=23 ∨ i=24 := by omega
  rcases possible with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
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

theorem profile : Nonempty (Profile 99) :=
  profile_from_rows 99 values rows (by decide +kernel)

#print axioms profile

end Erdos556External.Even47ProfileData99
