module
import all Erdos556External.Even47ProfileWitness
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini. Private profile certificate for the half-length 96. -/
namespace Erdos556External.Even47ProfileData96

open Erdos556External.Even47Numerics
open Erdos556External.Even47ProfileWitness
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def values (s : Nat) : Nat :=
  if s<383 then
    if s<191 then
      if s<95 then
        if s<47 then
          if s<23 then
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
              if s<17 then
                if s<14 then
                  if s<12 then
                    55
                  else
                    66+12*(s-12)
                else
                  if s<15 then
                    91
                  else
                    105+15*(s-15)
              else
                if s<20 then
                  if s<18 then
                    136
                  else
                    153+18*(s-18)
                else
                  if s<21 then
                    190
                  else
                    210+21*(s-21)
          else
            if s<35 then
              if s<29 then
                if s<26 then
                  if s<24 then
                    253
                  else
                    276+24*(s-24)
                else
                  if s<27 then
                    325
                  else
                    351+27*(s-27)
              else
                if s<32 then
                  if s<30 then
                    406
                  else
                    435+30*(s-30)
                else
                  if s<33 then
                    496
                  else
                    528+33*(s-33)
            else
              if s<41 then
                if s<38 then
                  if s<36 then
                    595
                  else
                    630+36*(s-36)
                else
                  if s<39 then
                    703
                  else
                    741+39*(s-39)
              else
                if s<44 then
                  if s<42 then
                    820
                  else
                    861+42*(s-42)
                else
                  if s<45 then
                    946
                  else
                    990+45*(s-45)
        else
          if s<71 then
            if s<59 then
              if s<53 then
                if s<50 then
                  if s<48 then
                    1081
                  else
                    1128+48*(s-48)
                else
                  if s<51 then
                    1225
                  else
                    1275+51*(s-51)
              else
                if s<56 then
                  if s<54 then
                    1378
                  else
                    1431+54*(s-54)
                else
                  if s<57 then
                    1540
                  else
                    1596+57*(s-57)
            else
              if s<65 then
                if s<62 then
                  if s<60 then
                    1711
                  else
                    1770+60*(s-60)
                else
                  if s<63 then
                    1891
                  else
                    1953+63*(s-63)
              else
                if s<68 then
                  if s<66 then
                    2080
                  else
                    2145+66*(s-66)
                else
                  if s<69 then
                    2278
                  else
                    2346+69*(s-69)
          else
            if s<83 then
              if s<77 then
                if s<74 then
                  if s<72 then
                    2485
                  else
                    2556+72*(s-72)
                else
                  if s<75 then
                    2701
                  else
                    2775+75*(s-75)
              else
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
              if s<89 then
                if s<86 then
                  if s<84 then
                    3403
                  else
                    3486+84*(s-84)
                else
                  if s<87 then
                    3655
                  else
                    3741+87*(s-87)
              else
                if s<92 then
                  if s<90 then
                    3916
                  else
                    4005+90*(s-90)
                else
                  if s<93 then
                    4186
                  else
                    4278+93*(s-93)
      else
        if s<143 then
          if s<119 then
            if s<107 then
              if s<101 then
                if s<98 then
                  if s<96 then
                    4465
                  else
                    4560+96*(s-96)
                else
                  if s<99 then
                    4753
                  else
                    4851+99*(s-99)
              else
                if s<104 then
                  if s<102 then
                    5050
                  else
                    5151+102*(s-102)
                else
                  if s<105 then
                    5356
                  else
                    5460+105*(s-105)
            else
              if s<113 then
                if s<110 then
                  if s<108 then
                    5671
                  else
                    5778+108*(s-108)
                else
                  if s<111 then
                    5995
                  else
                    6105+111*(s-111)
              else
                if s<116 then
                  if s<114 then
                    6328
                  else
                    6441+114*(s-114)
                else
                  if s<117 then
                    6670
                  else
                    6786+117*(s-117)
          else
            if s<131 then
              if s<125 then
                if s<122 then
                  if s<120 then
                    7021
                  else
                    7140+120*(s-120)
                else
                  if s<123 then
                    7381
                  else
                    7503+123*(s-123)
              else
                if s<128 then
                  if s<126 then
                    7750
                  else
                    7875+126*(s-126)
                else
                  if s<129 then
                    8128
                  else
                    8256+129*(s-129)
            else
              if s<137 then
                if s<134 then
                  if s<132 then
                    8515
                  else
                    8646+132*(s-132)
                else
                  if s<135 then
                    8911
                  else
                    9045+135*(s-135)
              else
                if s<140 then
                  if s<138 then
                    9316
                  else
                    9453+138*(s-138)
                else
                  if s<141 then
                    9730
                  else
                    9870+141*(s-141)
        else
          if s<167 then
            if s<155 then
              if s<149 then
                if s<146 then
                  if s<144 then
                    10153
                  else
                    10296+144*(s-144)
                else
                  if s<147 then
                    10585
                  else
                    10731+147*(s-147)
              else
                if s<152 then
                  if s<150 then
                    11026
                  else
                    11175+150*(s-150)
                else
                  if s<153 then
                    11476
                  else
                    11628+153*(s-153)
            else
              if s<161 then
                if s<158 then
                  if s<156 then
                    11935
                  else
                    12090+156*(s-156)
                else
                  if s<159 then
                    12403
                  else
                    12561+159*(s-159)
              else
                if s<164 then
                  if s<162 then
                    12880
                  else
                    13041+162*(s-162)
                else
                  if s<165 then
                    13366
                  else
                    13530+165*(s-165)
          else
            if s<179 then
              if s<173 then
                if s<170 then
                  if s<168 then
                    13861
                  else
                    14028+168*(s-168)
                else
                  if s<171 then
                    14365
                  else
                    14535+171*(s-171)
              else
                if s<176 then
                  if s<174 then
                    14878
                  else
                    15051+174*(s-174)
                else
                  if s<177 then
                    15400
                  else
                    15576+177*(s-177)
            else
              if s<185 then
                if s<182 then
                  if s<180 then
                    15931
                  else
                    16110+180*(s-180)
                else
                  if s<183 then
                    16471
                  else
                    16653+183*(s-183)
              else
                if s<188 then
                  if s<186 then
                    17020
                  else
                    17205+186*(s-186)
                else
                  if s<189 then
                    17578
                  else
                    17766+189*(s-189)
    else
      if s<287 then
        if s<239 then
          if s<215 then
            if s<203 then
              if s<197 then
                if s<194 then
                  if s<192 then
                    18145
                  else
                    18146+2*(s-192)
                else
                  if s<195 then
                    18151
                  else
                    18155+5*(s-195)
              else
                if s<200 then
                  if s<198 then
                    18166
                  else
                    18173+8*(s-198)
                else
                  if s<201 then
                    18190
                  else
                    18200+11*(s-201)
            else
              if s<209 then
                if s<206 then
                  if s<204 then
                    18223
                  else
                    18236+14*(s-204)
                else
                  if s<207 then
                    18265
                  else
                    18281+17*(s-207)
              else
                if s<212 then
                  if s<210 then
                    18316
                  else
                    18335+20*(s-210)
                else
                  if s<213 then
                    18376
                  else
                    18398+23*(s-213)
          else
            if s<227 then
              if s<221 then
                if s<218 then
                  if s<216 then
                    18445
                  else
                    18470+26*(s-216)
                else
                  if s<219 then
                    18523
                  else
                    18551+29*(s-219)
              else
                if s<224 then
                  if s<222 then
                    18610
                  else
                    18641+32*(s-222)
                else
                  if s<225 then
                    18706
                  else
                    18740+35*(s-225)
            else
              if s<233 then
                if s<230 then
                  if s<228 then
                    18811
                  else
                    18848+38*(s-228)
                else
                  if s<231 then
                    18925
                  else
                    18965+41*(s-231)
              else
                if s<236 then
                  if s<234 then
                    19048
                  else
                    19091+44*(s-234)
                else
                  if s<237 then
                    19180
                  else
                    19226+47*(s-237)
        else
          if s<263 then
            if s<251 then
              if s<245 then
                if s<242 then
                  if s<240 then
                    19321
                  else
                    19370+50*(s-240)
                else
                  if s<243 then
                    19471
                  else
                    19523+53*(s-243)
              else
                if s<248 then
                  if s<246 then
                    19630
                  else
                    19685+56*(s-246)
                else
                  if s<249 then
                    19798
                  else
                    19856+59*(s-249)
            else
              if s<257 then
                if s<254 then
                  if s<252 then
                    19975
                  else
                    20036+62*(s-252)
                else
                  if s<255 then
                    20161
                  else
                    20225+65*(s-255)
              else
                if s<260 then
                  if s<258 then
                    20356
                  else
                    20423+68*(s-258)
                else
                  if s<261 then
                    20560
                  else
                    20630+71*(s-261)
          else
            if s<275 then
              if s<269 then
                if s<266 then
                  if s<264 then
                    20773
                  else
                    20846+74*(s-264)
                else
                  if s<267 then
                    20995
                  else
                    21071+77*(s-267)
              else
                if s<272 then
                  if s<270 then
                    21226
                  else
                    21305+80*(s-270)
                else
                  if s<273 then
                    21466
                  else
                    21548+83*(s-273)
            else
              if s<281 then
                if s<278 then
                  if s<276 then
                    21715
                  else
                    21800+86*(s-276)
                else
                  if s<279 then
                    21973
                  else
                    22061+89*(s-279)
              else
                if s<284 then
                  if s<282 then
                    22240
                  else
                    22331+92*(s-282)
                else
                  if s<285 then
                    22516
                  else
                    22610+95*(s-285)
      else
        if s<335 then
          if s<311 then
            if s<299 then
              if s<293 then
                if s<290 then
                  if s<288 then
                    22801
                  else
                    22898+98*(s-288)
                else
                  if s<291 then
                    23095
                  else
                    23195+101*(s-291)
              else
                if s<296 then
                  if s<294 then
                    23398
                  else
                    23501+104*(s-294)
                else
                  if s<297 then
                    23710
                  else
                    23816+107*(s-297)
            else
              if s<305 then
                if s<302 then
                  if s<300 then
                    24031
                  else
                    24140+110*(s-300)
                else
                  if s<303 then
                    24361
                  else
                    24473+113*(s-303)
              else
                if s<308 then
                  if s<306 then
                    24700
                  else
                    24815+116*(s-306)
                else
                  if s<309 then
                    25048
                  else
                    25166+119*(s-309)
          else
            if s<323 then
              if s<317 then
                if s<314 then
                  if s<312 then
                    25405
                  else
                    25526+122*(s-312)
                else
                  if s<315 then
                    25771
                  else
                    25895+125*(s-315)
              else
                if s<320 then
                  if s<318 then
                    26146
                  else
                    26273+128*(s-318)
                else
                  if s<321 then
                    26530
                  else
                    26660+131*(s-321)
            else
              if s<329 then
                if s<326 then
                  if s<324 then
                    26923
                  else
                    27056+134*(s-324)
                else
                  if s<327 then
                    27325
                  else
                    27461+137*(s-327)
              else
                if s<332 then
                  if s<330 then
                    27736
                  else
                    27875+140*(s-330)
                else
                  if s<333 then
                    28156
                  else
                    28298+143*(s-333)
        else
          if s<359 then
            if s<347 then
              if s<341 then
                if s<338 then
                  if s<336 then
                    28585
                  else
                    28730+146*(s-336)
                else
                  if s<339 then
                    29023
                  else
                    29171+149*(s-339)
              else
                if s<344 then
                  if s<342 then
                    29470
                  else
                    29621+152*(s-342)
                else
                  if s<345 then
                    29926
                  else
                    30080+155*(s-345)
            else
              if s<353 then
                if s<350 then
                  if s<348 then
                    30391
                  else
                    30548+158*(s-348)
                else
                  if s<351 then
                    30865
                  else
                    31025+161*(s-351)
              else
                if s<356 then
                  if s<354 then
                    31348
                  else
                    31511+164*(s-354)
                else
                  if s<357 then
                    31840
                  else
                    32006+167*(s-357)
          else
            if s<371 then
              if s<365 then
                if s<362 then
                  if s<360 then
                    32341
                  else
                    32510+170*(s-360)
                else
                  if s<363 then
                    32851
                  else
                    33023+173*(s-363)
              else
                if s<368 then
                  if s<366 then
                    33370
                  else
                    33545+176*(s-366)
                else
                  if s<369 then
                    33898
                  else
                    34076+179*(s-369)
            else
              if s<377 then
                if s<374 then
                  if s<372 then
                    34435
                  else
                    34616+182*(s-372)
                else
                  if s<375 then
                    34981
                  else
                    35165+185*(s-375)
              else
                if s<380 then
                  if s<378 then
                    35536
                  else
                    35723+188*(s-378)
                else
                  if s<381 then
                    36100
                  else
                    36290+191*(s-381)
  else
    if s<574 then
      if s<478 then
        if s<430 then
          if s<406 then
            if s<394 then
              if s<388 then
                if s<385 then
                  36641+101*(s-383)
                else
                  36844+102*(s-385)
              else
                if s<391 then
                  37150+103*(s-388)
                else
                  if s<392 then
                    37459
                  else
                    37562+104*(s-392)
            else
              if s<400 then
                if s<397 then
                  37770+104*(s-394)
                else
                  38083+105*(s-397)
              else
                if s<403 then
                  38398+106*(s-400)
                else
                  if s<404 then
                    38716
                  else
                    38822+107*(s-404)
          else
            if s<418 then
              if s<412 then
                if s<409 then
                  39036+107*(s-406)
                else
                  39358+108*(s-409)
              else
                if s<415 then
                  39682+109*(s-412)
                else
                  if s<416 then
                    40009
                  else
                    40118+110*(s-416)
            else
              if s<424 then
                if s<421 then
                  40338+110*(s-418)
                else
                  40669+111*(s-421)
              else
                if s<427 then
                  41002+112*(s-424)
                else
                  if s<428 then
                    41338
                  else
                    41450+113*(s-428)
        else
          if s<454 then
            if s<442 then
              if s<436 then
                if s<433 then
                  41676+113*(s-430)
                else
                  42016+114*(s-433)
              else
                if s<439 then
                  42358+115*(s-436)
                else
                  if s<440 then
                    42703
                  else
                    42818+116*(s-440)
            else
              if s<448 then
                if s<445 then
                  43050+116*(s-442)
                else
                  43399+117*(s-445)
              else
                if s<451 then
                  43750+118*(s-448)
                else
                  if s<452 then
                    44104
                  else
                    44222+119*(s-452)
          else
            if s<466 then
              if s<460 then
                if s<457 then
                  44460+119*(s-454)
                else
                  44818+120*(s-457)
              else
                if s<463 then
                  45178+121*(s-460)
                else
                  if s<464 then
                    45541
                  else
                    45662+122*(s-464)
            else
              if s<472 then
                if s<469 then
                  45906+122*(s-466)
                else
                  46273+123*(s-469)
              else
                if s<475 then
                  46642+124*(s-472)
                else
                  if s<476 then
                    47014
                  else
                    47138+125*(s-476)
      else
        if s<526 then
          if s<502 then
            if s<490 then
              if s<484 then
                if s<481 then
                  47388+125*(s-478)
                else
                  47764+126*(s-481)
              else
                if s<487 then
                  48142+127*(s-484)
                else
                  if s<488 then
                    48523
                  else
                    48650+128*(s-488)
            else
              if s<496 then
                if s<493 then
                  48906+128*(s-490)
                else
                  49291+129*(s-493)
              else
                if s<499 then
                  49678+130*(s-496)
                else
                  if s<500 then
                    50068
                  else
                    50198+131*(s-500)
          else
            if s<514 then
              if s<508 then
                if s<505 then
                  50460+131*(s-502)
                else
                  50854+132*(s-505)
              else
                if s<511 then
                  51250+133*(s-508)
                else
                  if s<512 then
                    51649
                  else
                    51782+134*(s-512)
            else
              if s<520 then
                if s<517 then
                  52050+134*(s-514)
                else
                  52453+135*(s-517)
              else
                if s<523 then
                  52858+136*(s-520)
                else
                  if s<524 then
                    53266
                  else
                    53402+137*(s-524)
        else
          if s<550 then
            if s<538 then
              if s<532 then
                if s<529 then
                  53676+137*(s-526)
                else
                  54088+138*(s-529)
              else
                if s<535 then
                  54502+139*(s-532)
                else
                  if s<536 then
                    54919
                  else
                    55058+140*(s-536)
            else
              if s<544 then
                if s<541 then
                  55338+140*(s-538)
                else
                  55759+141*(s-541)
              else
                if s<547 then
                  56182+142*(s-544)
                else
                  if s<548 then
                    56608
                  else
                    56750+143*(s-548)
          else
            if s<562 then
              if s<556 then
                if s<553 then
                  57036+143*(s-550)
                else
                  57466+144*(s-553)
              else
                if s<559 then
                  57898+145*(s-556)
                else
                  if s<560 then
                    58333
                  else
                    58478+146*(s-560)
            else
              if s<568 then
                if s<565 then
                  58770+146*(s-562)
                else
                  59209+147*(s-565)
              else
                if s<571 then
                  59650+148*(s-568)
                else
                  if s<572 then
                    60094
                  else
                    60242+149*(s-572)
    else
      if s<670 then
        if s<622 then
          if s<598 then
            if s<586 then
              if s<580 then
                if s<577 then
                  60540+149*(s-574)
                else
                  60988+150*(s-577)
              else
                if s<583 then
                  61438+151*(s-580)
                else
                  if s<584 then
                    61891
                  else
                    62042+152*(s-584)
            else
              if s<592 then
                if s<589 then
                  62346+152*(s-586)
                else
                  62803+153*(s-589)
              else
                if s<595 then
                  63262+154*(s-592)
                else
                  if s<596 then
                    63724
                  else
                    63878+155*(s-596)
          else
            if s<610 then
              if s<604 then
                if s<601 then
                  64188+155*(s-598)
                else
                  64654+156*(s-601)
              else
                if s<607 then
                  65122+157*(s-604)
                else
                  if s<608 then
                    65593
                  else
                    65750+158*(s-608)
            else
              if s<616 then
                if s<613 then
                  66066+158*(s-610)
                else
                  66541+159*(s-613)
              else
                if s<619 then
                  67018+160*(s-616)
                else
                  if s<620 then
                    67498
                  else
                    67658+161*(s-620)
        else
          if s<646 then
            if s<634 then
              if s<628 then
                if s<625 then
                  67980+161*(s-622)
                else
                  68464+162*(s-625)
              else
                if s<631 then
                  68950+163*(s-628)
                else
                  if s<632 then
                    69439
                  else
                    69602+164*(s-632)
            else
              if s<640 then
                if s<637 then
                  69930+164*(s-634)
                else
                  70423+165*(s-637)
              else
                if s<643 then
                  70918+166*(s-640)
                else
                  if s<644 then
                    71416
                  else
                    71582+167*(s-644)
          else
            if s<658 then
              if s<652 then
                if s<649 then
                  71916+167*(s-646)
                else
                  72418+168*(s-649)
              else
                if s<655 then
                  72922+169*(s-652)
                else
                  if s<656 then
                    73429
                  else
                    73598+170*(s-656)
            else
              if s<664 then
                if s<661 then
                  73938+170*(s-658)
                else
                  74449+171*(s-661)
              else
                if s<667 then
                  74962+172*(s-664)
                else
                  if s<668 then
                    75478
                  else
                    75650+173*(s-668)
      else
        if s<718 then
          if s<694 then
            if s<682 then
              if s<676 then
                if s<673 then
                  75996+173*(s-670)
                else
                  76516+174*(s-673)
              else
                if s<679 then
                  77055+192*(s-676)
                else
                  if s<680 then
                    77631
                  else
                    77823+193*(s-680)
            else
              if s<688 then
                if s<685 then
                  78209+193*(s-682)
                else
                  78788+194*(s-685)
              else
                if s<691 then
                  79370+195*(s-688)
                else
                  if s<692 then
                    79954
                  else
                    80150+195*(s-692)
          else
            if s<706 then
              if s<700 then
                if s<697 then
                  if s<695 then
                    80541
                  else
                    80736+196*(s-695)
                else
                  if s<698 then
                    81129
                  else
                    81325+197*(s-698)
              else
                if s<703 then
                  if s<701 then
                    81719
                  else
                    81916+198*(s-701)
                else
                  82311+198*(s-703)
            else
              if s<712 then
                if s<709 then
                  if s<707 then
                    82906
                  else
                    83104+199*(s-707)
                else
                  if s<710 then
                    83502
                  else
                    83701+200*(s-710)
              else
                if s<715 then
                  if s<713 then
                    84101
                  else
                    84300+201*(s-713)
                else
                  84701+201*(s-715)
        else
          if s<742 then
            if s<730 then
              if s<724 then
                if s<721 then
                  if s<719 then
                    85304
                  else
                    85505+202*(s-719)
                else
                  if s<722 then
                    85908
                  else
                    86110+203*(s-722)
              else
                if s<727 then
                  86515+203*(s-724)
                else
                  if s<728 then
                    87124
                  else
                    87327+204*(s-728)
            else
              if s<736 then
                if s<733 then
                  87735+204*(s-730)
                else
                  88348+205*(s-733)
              else
                if s<739 then
                  if s<737 then
                    88963
                  else
                    89168+206*(s-737)
                else
                  89580+206*(s-739)
          else
            if s<754 then
              if s<748 then
                if s<745 then
                  90199+207*(s-742)
                else
                  90820+208*(s-745)
              else
                if s<751 then
                  91444+208*(s-748)
                else
                  92069+209*(s-751)
            else
              if s<760 then
                if s<757 then
                  92696+210*(s-754)
                else
                  if s<758 then
                    93326
                  else
                    93536+211*(s-758)
              else
                if s<763 then
                  if s<761 then
                    93957
                  else
                    94168+212*(s-761)
                else
                  94591+212*(s-763)

private theorem slice_0 :
    FiniteBooleanRows.slice 766 32 (row 96 values) 0=true := by decide +kernel

private theorem slice_1 :
    FiniteBooleanRows.slice 766 32 (row 96 values) 1=true := by decide +kernel

private theorem slice_2 :
    FiniteBooleanRows.slice 766 32 (row 96 values) 2=true := by decide +kernel

private theorem slice_3 :
    FiniteBooleanRows.slice 766 32 (row 96 values) 3=true := by decide +kernel

private theorem slice_4 :
    FiniteBooleanRows.slice 766 32 (row 96 values) 4=true := by decide +kernel

private theorem slice_5 :
    FiniteBooleanRows.slice 766 32 (row 96 values) 5=true := by decide +kernel

private theorem slice_6 :
    FiniteBooleanRows.slice 766 32 (row 96 values) 6=true := by decide +kernel

private theorem slice_7 :
    FiniteBooleanRows.slice 766 32 (row 96 values) 7=true := by decide +kernel

private theorem slice_8 :
    FiniteBooleanRows.slice 766 32 (row 96 values) 8=true := by decide +kernel

private theorem slice_9 :
    FiniteBooleanRows.slice 766 32 (row 96 values) 9=true := by decide +kernel

private theorem slice_10 :
    FiniteBooleanRows.slice 766 32 (row 96 values) 10=true := by decide +kernel

private theorem slice_11 :
    FiniteBooleanRows.slice 766 32 (row 96 values) 11=true := by decide +kernel

private theorem slice_12 :
    FiniteBooleanRows.slice 766 32 (row 96 values) 12=true := by decide +kernel

private theorem slice_13 :
    FiniteBooleanRows.slice 766 32 (row 96 values) 13=true := by decide +kernel

private theorem slice_14 :
    FiniteBooleanRows.slice 766 32 (row 96 values) 14=true := by decide +kernel

private theorem slice_15 :
    FiniteBooleanRows.slice 766 32 (row 96 values) 15=true := by decide +kernel

private theorem slice_16 :
    FiniteBooleanRows.slice 766 32 (row 96 values) 16=true := by decide +kernel

private theorem slice_17 :
    FiniteBooleanRows.slice 766 32 (row 96 values) 17=true := by decide +kernel

private theorem slice_18 :
    FiniteBooleanRows.slice 766 32 (row 96 values) 18=true := by decide +kernel

private theorem slice_19 :
    FiniteBooleanRows.slice 766 32 (row 96 values) 19=true := by decide +kernel

private theorem slice_20 :
    FiniteBooleanRows.slice 766 32 (row 96 values) 20=true := by decide +kernel

private theorem slice_21 :
    FiniteBooleanRows.slice 766 32 (row 96 values) 21=true := by decide +kernel

private theorem slice_22 :
    FiniteBooleanRows.slice 766 32 (row 96 values) 22=true := by decide +kernel

private theorem slice_23 :
    FiniteBooleanRows.slice 766 32 (row 96 values) 23=true := by decide +kernel

private theorem rows : (List.range (order 96+1)).all (row 96 values)=true := by
  apply FiniteBooleanRows.of_slices (width := 32) (by decide)
  intro i within
  change i<24 at within
  have possible : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14
    ∨ i=15 ∨ i=16 ∨ i=17 ∨ i=18 ∨ i=19 ∨ i=20 ∨ i=21 ∨ i=22 ∨ i=23 := by omega
  rcases possible with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

theorem profile : Nonempty (Profile 96) :=
  profile_from_rows 96 values rows (by decide +kernel)

#print axioms profile

end Erdos556External.Even47ProfileData96
