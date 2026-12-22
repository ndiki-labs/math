module
import all Erdos556External.Even47ProfileWitness
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini. Private profile certificate for the half-length 100. -/
namespace Erdos556External.Even47ProfileData100

open Erdos556External.Even47Numerics
open Erdos556External.Even47ProfileWitness
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def values (s : Nat) : Nat :=
  if s<399 then
    if s<199 then
      if s<99 then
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
          if s<74 then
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
                  if s<72 then
                    2415+70*(s-70)
                  else
                    2556+72*(s-72)
          else
            if s<86 then
              if s<80 then
                if s<77 then
                  if s<75 then
                    2701
                  else
                    2775+75*(s-75)
                else
                  if s<78 then
                    2926
                  else
                    3003+78*(s-78)
              else
                if s<83 then
                  if s<81 then
                    3160
                  else
                    3240+81*(s-81)
                else
                  if s<84 then
                    3403
                  else
                    3486+84*(s-84)
            else
              if s<92 then
                if s<89 then
                  if s<87 then
                    3655
                  else
                    3741+87*(s-87)
                else
                  if s<90 then
                    3916
                  else
                    4005+90*(s-90)
              else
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
        if s<149 then
          if s<124 then
            if s<111 then
              if s<105 then
                if s<102 then
                  if s<100 then
                    4851
                  else
                    4950+100*(s-100)
                else
                  if s<103 then
                    5151
                  else
                    5253+103*(s-103)
              else
                if s<108 then
                  if s<106 then
                    5460
                  else
                    5565+106*(s-106)
                else
                  if s<109 then
                    5778
                  else
                    5886+109*(s-109)
            else
              if s<117 then
                if s<114 then
                  if s<112 then
                    6105
                  else
                    6216+112*(s-112)
                else
                  if s<115 then
                    6441
                  else
                    6555+115*(s-115)
              else
                if s<120 then
                  if s<118 then
                    6786
                  else
                    6903+118*(s-118)
                else
                  if s<122 then
                    7140+120*(s-120)
                  else
                    7381+122*(s-122)
          else
            if s<136 then
              if s<130 then
                if s<127 then
                  if s<125 then
                    7626
                  else
                    7750+125*(s-125)
                else
                  if s<128 then
                    8001
                  else
                    8128+128*(s-128)
              else
                if s<133 then
                  if s<131 then
                    8385
                  else
                    8515+131*(s-131)
                else
                  if s<134 then
                    8778
                  else
                    8911+134*(s-134)
            else
              if s<142 then
                if s<139 then
                  if s<137 then
                    9180
                  else
                    9316+137*(s-137)
                else
                  if s<140 then
                    9591
                  else
                    9730+140*(s-140)
              else
                if s<145 then
                  if s<143 then
                    10011
                  else
                    10153+143*(s-143)
                else
                  if s<147 then
                    10440+145*(s-145)
                  else
                    10731+147*(s-147)
        else
          if s<174 then
            if s<161 then
              if s<155 then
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
              if s<167 then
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
                if s<170 then
                  if s<168 then
                    13861
                  else
                    14028+168*(s-168)
                else
                  if s<172 then
                    14365+170*(s-170)
                  else
                    14706+172*(s-172)
          else
            if s<186 then
              if s<180 then
                if s<177 then
                  if s<175 then
                    15051
                  else
                    15225+175*(s-175)
                else
                  if s<178 then
                    15576
                  else
                    15753+178*(s-178)
              else
                if s<183 then
                  if s<181 then
                    16110
                  else
                    16290+181*(s-181)
                else
                  if s<184 then
                    16653
                  else
                    16836+184*(s-184)
            else
              if s<192 then
                if s<189 then
                  if s<187 then
                    17205
                  else
                    17391+187*(s-187)
                else
                  if s<190 then
                    17766
                  else
                    17955+190*(s-190)
              else
                if s<195 then
                  if s<193 then
                    18336
                  else
                    18528+193*(s-193)
                else
                  if s<197 then
                    18915+195*(s-195)
                  else
                    19306+197*(s-197)
    else
      if s<299 then
        if s<249 then
          if s<224 then
            if s<211 then
              if s<205 then
                if s<202 then
                  if s<200 then
                    19701
                  else
                    19702+2*(s-200)
                else
                  if s<203 then
                    19707
                  else
                    19711+5*(s-203)
              else
                if s<208 then
                  if s<206 then
                    19722
                  else
                    19729+8*(s-206)
                else
                  if s<209 then
                    19746
                  else
                    19756+11*(s-209)
            else
              if s<217 then
                if s<214 then
                  if s<212 then
                    19779
                  else
                    19792+14*(s-212)
                else
                  if s<215 then
                    19821
                  else
                    19837+17*(s-215)
              else
                if s<220 then
                  if s<218 then
                    19872
                  else
                    19891+20*(s-218)
                else
                  if s<222 then
                    19932+22*(s-220)
                  else
                    19977+24*(s-222)
          else
            if s<236 then
              if s<230 then
                if s<227 then
                  if s<225 then
                    20026
                  else
                    20052+27*(s-225)
                else
                  if s<228 then
                    20107
                  else
                    20136+30*(s-228)
              else
                if s<233 then
                  if s<231 then
                    20197
                  else
                    20229+33*(s-231)
                else
                  if s<234 then
                    20296
                  else
                    20331+36*(s-234)
            else
              if s<242 then
                if s<239 then
                  if s<237 then
                    20404
                  else
                    20442+39*(s-237)
                else
                  if s<240 then
                    20521
                  else
                    20562+42*(s-240)
              else
                if s<245 then
                  if s<243 then
                    20647
                  else
                    20691+45*(s-243)
                else
                  if s<247 then
                    20782+47*(s-245)
                  else
                    20877+49*(s-247)
        else
          if s<274 then
            if s<261 then
              if s<255 then
                if s<252 then
                  if s<250 then
                    20976
                  else
                    21027+52*(s-250)
                else
                  if s<253 then
                    21132
                  else
                    21186+55*(s-253)
              else
                if s<258 then
                  if s<256 then
                    21297
                  else
                    21354+58*(s-256)
                else
                  if s<259 then
                    21471
                  else
                    21531+61*(s-259)
            else
              if s<267 then
                if s<264 then
                  if s<262 then
                    21654
                  else
                    21717+64*(s-262)
                else
                  if s<265 then
                    21846
                  else
                    21912+67*(s-265)
              else
                if s<270 then
                  if s<268 then
                    22047
                  else
                    22116+70*(s-268)
                else
                  if s<272 then
                    22257+72*(s-270)
                  else
                    22402+74*(s-272)
          else
            if s<286 then
              if s<280 then
                if s<277 then
                  if s<275 then
                    22551
                  else
                    22627+77*(s-275)
                else
                  if s<278 then
                    22782
                  else
                    22861+80*(s-278)
              else
                if s<283 then
                  if s<281 then
                    23022
                  else
                    23104+83*(s-281)
                else
                  if s<284 then
                    23271
                  else
                    23356+86*(s-284)
            else
              if s<292 then
                if s<289 then
                  if s<287 then
                    23529
                  else
                    23617+89*(s-287)
                else
                  if s<290 then
                    23796
                  else
                    23887+92*(s-290)
              else
                if s<295 then
                  if s<293 then
                    24072
                  else
                    24166+95*(s-293)
                else
                  if s<297 then
                    24357+97*(s-295)
                  else
                    24552+99*(s-297)
      else
        if s<349 then
          if s<324 then
            if s<311 then
              if s<305 then
                if s<302 then
                  if s<300 then
                    24751
                  else
                    24852+102*(s-300)
                else
                  if s<303 then
                    25057
                  else
                    25161+105*(s-303)
              else
                if s<308 then
                  if s<306 then
                    25372
                  else
                    25479+108*(s-306)
                else
                  if s<309 then
                    25696
                  else
                    25806+111*(s-309)
            else
              if s<317 then
                if s<314 then
                  if s<312 then
                    26029
                  else
                    26142+114*(s-312)
                else
                  if s<315 then
                    26371
                  else
                    26487+117*(s-315)
              else
                if s<320 then
                  if s<318 then
                    26722
                  else
                    26841+120*(s-318)
                else
                  if s<322 then
                    27082+122*(s-320)
                  else
                    27327+124*(s-322)
          else
            if s<336 then
              if s<330 then
                if s<327 then
                  if s<325 then
                    27576
                  else
                    27702+127*(s-325)
                else
                  if s<328 then
                    27957
                  else
                    28086+130*(s-328)
              else
                if s<333 then
                  if s<331 then
                    28347
                  else
                    28479+133*(s-331)
                else
                  if s<334 then
                    28746
                  else
                    28881+136*(s-334)
            else
              if s<342 then
                if s<339 then
                  if s<337 then
                    29154
                  else
                    29292+139*(s-337)
                else
                  if s<340 then
                    29571
                  else
                    29712+142*(s-340)
              else
                if s<345 then
                  if s<343 then
                    29997
                  else
                    30141+145*(s-343)
                else
                  if s<347 then
                    30432+147*(s-345)
                  else
                    30727+149*(s-347)
        else
          if s<374 then
            if s<361 then
              if s<355 then
                if s<352 then
                  if s<350 then
                    31026
                  else
                    31177+152*(s-350)
                else
                  if s<353 then
                    31482
                  else
                    31636+155*(s-353)
              else
                if s<358 then
                  if s<356 then
                    31947
                  else
                    32104+158*(s-356)
                else
                  if s<359 then
                    32421
                  else
                    32581+161*(s-359)
            else
              if s<367 then
                if s<364 then
                  if s<362 then
                    32904
                  else
                    33067+164*(s-362)
                else
                  if s<365 then
                    33396
                  else
                    33562+167*(s-365)
              else
                if s<370 then
                  if s<368 then
                    33897
                  else
                    34066+170*(s-368)
                else
                  if s<372 then
                    34407+172*(s-370)
                  else
                    34752+174*(s-372)
          else
            if s<386 then
              if s<380 then
                if s<377 then
                  if s<375 then
                    35101
                  else
                    35277+177*(s-375)
                else
                  if s<378 then
                    35632
                  else
                    35811+180*(s-378)
              else
                if s<383 then
                  if s<381 then
                    36172
                  else
                    36354+183*(s-381)
                else
                  if s<384 then
                    36721
                  else
                    36906+186*(s-384)
            else
              if s<392 then
                if s<389 then
                  if s<387 then
                    37279
                  else
                    37467+189*(s-387)
                else
                  if s<390 then
                    37846
                  else
                    38037+192*(s-390)
              else
                if s<395 then
                  if s<393 then
                    38422
                  else
                    38616+195*(s-393)
                else
                  if s<397 then
                    39007+197*(s-395)
                  else
                    39402+199*(s-397)
  else
    if s<598 then
      if s<498 then
        if s<448 then
          if s<423 then
            if s<411 then
              if s<405 then
                if s<402 then
                  if s<400 then
                    39753
                  else
                    39858+106*(s-400)
                else
                  40070+106*(s-402)
              else
                if s<408 then
                  40389+107*(s-405)
                else
                  40710+108*(s-408)
            else
              if s<417 then
                if s<414 then
                  if s<412 then
                    41034
                  else
                    41142+109*(s-412)
                else
                  41360+109*(s-414)
              else
                if s<420 then
                  41688+110*(s-417)
                else
                  42018+111*(s-420)
          else
            if s<435 then
              if s<429 then
                if s<426 then
                  if s<424 then
                    42351
                  else
                    42462+112*(s-424)
                else
                  42686+112*(s-426)
              else
                if s<432 then
                  43023+113*(s-429)
                else
                  43362+114*(s-432)
            else
              if s<441 then
                if s<438 then
                  if s<436 then
                    43704
                  else
                    43818+115*(s-436)
                else
                  44048+115*(s-438)
              else
                if s<444 then
                  44394+116*(s-441)
                else
                  44742+117*(s-444)
        else
          if s<473 then
            if s<460 then
              if s<454 then
                if s<451 then
                  45210+118*(s-448)
                else
                  if s<452 then
                    45564
                  else
                    45682+119*(s-452)
              else
                if s<457 then
                  45920+119*(s-454)
                else
                  46278+120*(s-457)
            else
              if s<466 then
                if s<463 then
                  46638+121*(s-460)
                else
                  if s<464 then
                    47001
                  else
                    47122+122*(s-464)
              else
                if s<469 then
                  47366+122*(s-466)
                else
                  47733+123*(s-469)
          else
            if s<485 then
              if s<479 then
                if s<476 then
                  48226+124*(s-473)
                else
                  48598+125*(s-476)
              else
                if s<482 then
                  if s<480 then
                    48973
                  else
                    49098+126*(s-480)
                else
                  49350+126*(s-482)
            else
              if s<491 then
                if s<488 then
                  49729+127*(s-485)
                else
                  50110+128*(s-488)
              else
                if s<494 then
                  if s<492 then
                    50494
                  else
                    50622+129*(s-492)
                else
                  if s<496 then
                    50880+129*(s-494)
                  else
                    51138+130*(s-496)
      else
        if s<548 then
          if s<523 then
            if s<510 then
              if s<504 then
                if s<501 then
                  51398+130*(s-498)
                else
                  51789+131*(s-501)
              else
                if s<507 then
                  52182+132*(s-504)
                else
                  if s<508 then
                    52578
                  else
                    52710+133*(s-508)
            else
              if s<516 then
                if s<513 then
                  52976+133*(s-510)
                else
                  53376+134*(s-513)
              else
                if s<519 then
                  53778+135*(s-516)
                else
                  if s<521 then
                    54183+135*(s-519)
                  else
                    54454+136*(s-521)
          else
            if s<535 then
              if s<529 then
                if s<526 then
                  if s<524 then
                    54726
                  else
                    54862+137*(s-524)
                else
                  55136+137*(s-526)
              else
                if s<532 then
                  55548+138*(s-529)
                else
                  55962+139*(s-532)
            else
              if s<541 then
                if s<538 then
                  if s<536 then
                    56379
                  else
                    56518+140*(s-536)
                else
                  56798+140*(s-538)
              else
                if s<544 then
                  57219+141*(s-541)
                else
                  57642+142*(s-544)
        else
          if s<573 then
            if s<560 then
              if s<554 then
                if s<551 then
                  58210+143*(s-548)
                else
                  if s<552 then
                    58639
                  else
                    58782+144*(s-552)
              else
                if s<557 then
                  59070+144*(s-554)
                else
                  59503+145*(s-557)
            else
              if s<566 then
                if s<563 then
                  59938+146*(s-560)
                else
                  if s<564 then
                    60376
                  else
                    60522+147*(s-564)
              else
                if s<569 then
                  60816+147*(s-566)
                else
                  61258+148*(s-569)
          else
            if s<585 then
              if s<579 then
                if s<576 then
                  61851+149*(s-573)
                else
                  62298+150*(s-576)
              else
                if s<582 then
                  if s<580 then
                    62748
                  else
                    62898+151*(s-580)
                else
                  63200+151*(s-582)
            else
              if s<591 then
                if s<588 then
                  63654+152*(s-585)
                else
                  64110+153*(s-588)
              else
                if s<594 then
                  if s<592 then
                    64569
                  else
                    64722+154*(s-592)
                else
                  if s<596 then
                    65030+154*(s-594)
                  else
                    65338+155*(s-596)
    else
      if s<698 then
        if s<648 then
          if s<623 then
            if s<610 then
              if s<604 then
                if s<601 then
                  65648+155*(s-598)
                else
                  66114+156*(s-601)
              else
                if s<607 then
                  66582+157*(s-604)
                else
                  if s<608 then
                    67053
                  else
                    67210+158*(s-608)
            else
              if s<616 then
                if s<613 then
                  67526+158*(s-610)
                else
                  68001+159*(s-613)
              else
                if s<619 then
                  68478+160*(s-616)
                else
                  if s<621 then
                    68958+160*(s-619)
                  else
                    69279+161*(s-621)
          else
            if s<635 then
              if s<629 then
                if s<626 then
                  if s<624 then
                    69601
                  else
                    69762+162*(s-624)
                else
                  70086+162*(s-626)
              else
                if s<632 then
                  70573+163*(s-629)
                else
                  71062+164*(s-632)
            else
              if s<641 then
                if s<638 then
                  if s<636 then
                    71554
                  else
                    71718+165*(s-636)
                else
                  72048+165*(s-638)
              else
                if s<644 then
                  72544+166*(s-641)
                else
                  73042+167*(s-644)
        else
          if s<673 then
            if s<660 then
              if s<654 then
                if s<651 then
                  73710+168*(s-648)
                else
                  if s<652 then
                    74214
                  else
                    74382+169*(s-652)
              else
                if s<657 then
                  74720+169*(s-654)
                else
                  75228+170*(s-657)
            else
              if s<666 then
                if s<663 then
                  75738+171*(s-660)
                else
                  if s<664 then
                    76251
                  else
                    76422+172*(s-664)
              else
                if s<669 then
                  76766+172*(s-666)
                else
                  77283+173*(s-669)
          else
            if s<685 then
              if s<679 then
                if s<676 then
                  77976+174*(s-673)
                else
                  78498+175*(s-676)
              else
                if s<682 then
                  if s<680 then
                    79023
                  else
                    79198+176*(s-680)
                else
                  79550+176*(s-682)
            else
              if s<691 then
                if s<688 then
                  80079+177*(s-685)
                else
                  80610+178*(s-688)
              else
                if s<694 then
                  if s<692 then
                    81144
                  else
                    81322+179*(s-692)
                else
                  if s<696 then
                    81680+179*(s-694)
                  else
                    82038+180*(s-696)
      else
        if s<748 then
          if s<723 then
            if s<710 then
              if s<704 then
                if s<701 then
                  if s<699 then
                    82398
                  else
                    82591+198*(s-699)
                else
                  82988+199*(s-701)
              else
                if s<707 then
                  83585+200*(s-704)
                else
                  if s<708 then
                    84185
                  else
                    84385+201*(s-708)
            else
              if s<716 then
                if s<713 then
                  84787+201*(s-710)
                else
                  85390+202*(s-713)
              else
                if s<719 then
                  if s<717 then
                    85996
                  else
                    86198+203*(s-717)
                else
                  if s<721 then
                    86604+203*(s-719)
                  else
                    87010+204*(s-721)
          else
            if s<735 then
              if s<729 then
                if s<726 then
                  87418+204*(s-723)
                else
                  88030+205*(s-726)
              else
                if s<732 then
                  if s<730 then
                    88645
                  else
                    88850+206*(s-730)
                else
                  89262+206*(s-732)
            else
              if s<741 then
                if s<738 then
                  if s<736 then
                    89881
                  else
                    90087+207*(s-736)
                else
                  if s<739 then
                    90502
                  else
                    90709+208*(s-739)
              else
                if s<744 then
                  91125+208*(s-741)
                else
                  91750+209*(s-744)
        else
          if s<773 then
            if s<760 then
              if s<754 then
                if s<751 then
                  92586+210*(s-748)
                else
                  if s<752 then
                    93216
                  else
                    93427+210*(s-752)
              else
                if s<757 then
                  if s<755 then
                    93848
                  else
                    94059+212*(s-755)
                else
                  94482+212*(s-757)
            else
              if s<766 then
                95118+213*(s-760)
              else
                if s<769 then
                  96397+214*(s-766)
                else
                  if s<771 then
                    97039+215*(s-769)
                  else
                    97468+215*(s-771)
          else
            if s<785 then
              if s<779 then
                if s<776 then
                  if s<774 then
                    97899
                  else
                    98114+216*(s-774)
                else
                  98546+216*(s-776)
              else
                if s<782 then
                  99195+217*(s-779)
                else
                  if s<783 then
                    99846
                  else
                    100064+217*(s-783)
            else
              if s<791 then
                if s<788 then
                  if s<786 then
                    100499
                  else
                    100718+218*(s-786)
                else
                  101155+219*(s-788)
              else
                if s<794 then
                  101812+220*(s-791)
                else
                  if s<796 then
                    102472+220*(s-794)
                  else
                    102913+220*(s-796)

private theorem slice_0 :
    FiniteBooleanRows.slice 798 32 (row 100 values) 0=true := by decide +kernel

private theorem slice_1 :
    FiniteBooleanRows.slice 798 32 (row 100 values) 1=true := by decide +kernel

private theorem slice_2 :
    FiniteBooleanRows.slice 798 32 (row 100 values) 2=true := by decide +kernel

private theorem slice_3 :
    FiniteBooleanRows.slice 798 32 (row 100 values) 3=true := by decide +kernel

private theorem slice_4 :
    FiniteBooleanRows.slice 798 32 (row 100 values) 4=true := by decide +kernel

private theorem slice_5 :
    FiniteBooleanRows.slice 798 32 (row 100 values) 5=true := by decide +kernel

private theorem slice_6 :
    FiniteBooleanRows.slice 798 32 (row 100 values) 6=true := by decide +kernel

private theorem slice_7 :
    FiniteBooleanRows.slice 798 32 (row 100 values) 7=true := by decide +kernel

private theorem slice_8 :
    FiniteBooleanRows.slice 798 32 (row 100 values) 8=true := by decide +kernel

private theorem slice_9 :
    FiniteBooleanRows.slice 798 32 (row 100 values) 9=true := by decide +kernel

private theorem slice_10 :
    FiniteBooleanRows.slice 798 32 (row 100 values) 10=true := by decide +kernel

private theorem slice_11 :
    FiniteBooleanRows.slice 798 32 (row 100 values) 11=true := by decide +kernel

private theorem slice_12 :
    FiniteBooleanRows.slice 798 32 (row 100 values) 12=true := by decide +kernel

private theorem slice_13 :
    FiniteBooleanRows.slice 798 32 (row 100 values) 13=true := by decide +kernel

private theorem slice_14 :
    FiniteBooleanRows.slice 798 32 (row 100 values) 14=true := by decide +kernel

private theorem slice_15 :
    FiniteBooleanRows.slice 798 32 (row 100 values) 15=true := by decide +kernel

private theorem slice_16 :
    FiniteBooleanRows.slice 798 32 (row 100 values) 16=true := by decide +kernel

private theorem slice_17 :
    FiniteBooleanRows.slice 798 32 (row 100 values) 17=true := by decide +kernel

private theorem slice_18 :
    FiniteBooleanRows.slice 798 32 (row 100 values) 18=true := by decide +kernel

private theorem slice_19 :
    FiniteBooleanRows.slice 798 32 (row 100 values) 19=true := by decide +kernel

private theorem slice_20 :
    FiniteBooleanRows.slice 798 32 (row 100 values) 20=true := by decide +kernel

private theorem slice_21 :
    FiniteBooleanRows.slice 798 32 (row 100 values) 21=true := by decide +kernel

private theorem slice_22 :
    FiniteBooleanRows.slice 798 32 (row 100 values) 22=true := by decide +kernel

private theorem slice_23 :
    FiniteBooleanRows.slice 798 32 (row 100 values) 23=true := by decide +kernel

private theorem slice_24 :
    FiniteBooleanRows.slice 798 32 (row 100 values) 24=true := by decide +kernel

private theorem rows : (List.range (order 100+1)).all (row 100 values)=true := by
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

theorem profile : Nonempty (Profile 100) :=
  profile_from_rows 100 values rows (by decide +kernel)

#print axioms profile

end Erdos556External.Even47ProfileData100
