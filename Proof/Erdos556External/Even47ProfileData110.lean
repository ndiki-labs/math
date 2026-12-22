module
import all Erdos556External.Even47ProfileWitness
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini. Private profile certificate for the half-length 110. -/
namespace Erdos556External.Even47ProfileData110

open Erdos556External.Even47Numerics
open Erdos556External.Even47ProfileWitness
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def values (s : Nat) : Nat :=
  if s<439 then
    if s<219 then
      if s<109 then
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
            if s<95 then
              if s<88 then
                if s<84 then
                  if s<82 then
                    3240
                  else
                    3321+82*(s-82)
                else
                  if s<86 then
                    3486+84*(s-84)
                  else
                    3655+86*(s-86)
              else
                if s<91 then
                  if s<89 then
                    3828
                  else
                    3916+89*(s-89)
                else
                  if s<93 then
                    4095+91*(s-91)
                  else
                    4278+93*(s-93)
            else
              if s<102 then
                if s<98 then
                  if s<96 then
                    4465
                  else
                    4560+96*(s-96)
                else
                  if s<100 then
                    4753+98*(s-98)
                  else
                    4950+100*(s-100)
              else
                if s<105 then
                  if s<103 then
                    5151
                  else
                    5253+103*(s-103)
                else
                  if s<107 then
                    5460+105*(s-105)
                  else
                    5671+107*(s-107)
      else
        if s<164 then
          if s<136 then
            if s<122 then
              if s<115 then
                if s<112 then
                  if s<110 then
                    5886
                  else
                    5995+110*(s-110)
                else
                  if s<113 then
                    6216
                  else
                    6328+113*(s-113)
              else
                if s<118 then
                  if s<116 then
                    6555
                  else
                    6670+116*(s-116)
                else
                  if s<120 then
                    6903+118*(s-118)
                  else
                    7140+120*(s-120)
            else
              if s<129 then
                if s<125 then
                  if s<123 then
                    7381
                  else
                    7503+123*(s-123)
                else
                  if s<127 then
                    7750+125*(s-125)
                  else
                    8001+127*(s-127)
              else
                if s<132 then
                  if s<130 then
                    8256
                  else
                    8385+130*(s-130)
                else
                  if s<134 then
                    8646+132*(s-132)
                  else
                    8911+134*(s-134)
          else
            if s<150 then
              if s<143 then
                if s<139 then
                  if s<137 then
                    9180
                  else
                    9316+137*(s-137)
                else
                  if s<141 then
                    9591+139*(s-139)
                  else
                    9870+141*(s-141)
              else
                if s<146 then
                  if s<144 then
                    10153
                  else
                    10296+144*(s-144)
                else
                  if s<148 then
                    10585+146*(s-146)
                  else
                    10878+148*(s-148)
            else
              if s<157 then
                if s<153 then
                  if s<151 then
                    11175
                  else
                    11325+151*(s-151)
                else
                  if s<155 then
                    11628+153*(s-153)
                  else
                    11935+155*(s-155)
              else
                if s<160 then
                  if s<158 then
                    12246
                  else
                    12403+158*(s-158)
                else
                  if s<162 then
                    12720+160*(s-160)
                  else
                    13041+162*(s-162)
        else
          if s<191 then
            if s<177 then
              if s<170 then
                if s<167 then
                  if s<165 then
                    13366
                  else
                    13530+165*(s-165)
                else
                  if s<168 then
                    13861
                  else
                    14028+168*(s-168)
              else
                if s<173 then
                  if s<171 then
                    14365
                  else
                    14535+171*(s-171)
                else
                  if s<175 then
                    14878+173*(s-173)
                  else
                    15225+175*(s-175)
            else
              if s<184 then
                if s<180 then
                  if s<178 then
                    15576
                  else
                    15753+178*(s-178)
                else
                  if s<182 then
                    16110+180*(s-180)
                  else
                    16471+182*(s-182)
              else
                if s<187 then
                  if s<185 then
                    16836
                  else
                    17020+185*(s-185)
                else
                  if s<189 then
                    17391+187*(s-187)
                  else
                    17766+189*(s-189)
          else
            if s<205 then
              if s<198 then
                if s<194 then
                  if s<192 then
                    18145
                  else
                    18336+192*(s-192)
                else
                  if s<196 then
                    18721+194*(s-194)
                  else
                    19110+196*(s-196)
              else
                if s<201 then
                  if s<199 then
                    19503
                  else
                    19701+199*(s-199)
                else
                  if s<203 then
                    20100+201*(s-201)
                  else
                    20503+203*(s-203)
            else
              if s<212 then
                if s<208 then
                  if s<206 then
                    20910
                  else
                    21115+206*(s-206)
                else
                  if s<210 then
                    21528+208*(s-208)
                  else
                    21945+210*(s-210)
              else
                if s<215 then
                  if s<213 then
                    22366
                  else
                    22578+213*(s-213)
                else
                  if s<217 then
                    23005+215*(s-215)
                  else
                    23436+217*(s-217)
    else
      if s<329 then
        if s<274 then
          if s<246 then
            if s<232 then
              if s<225 then
                if s<222 then
                  if s<220 then
                    23871
                  else
                    23872+2*(s-220)
                else
                  if s<223 then
                    23877
                  else
                    23881+5*(s-223)
              else
                if s<228 then
                  if s<226 then
                    23892
                  else
                    23899+8*(s-226)
                else
                  if s<230 then
                    23916+10*(s-228)
                  else
                    23937+12*(s-230)
            else
              if s<239 then
                if s<235 then
                  if s<233 then
                    23962
                  else
                    23976+15*(s-233)
                else
                  if s<237 then
                    24007+17*(s-235)
                  else
                    24042+19*(s-237)
              else
                if s<242 then
                  if s<240 then
                    24081
                  else
                    24102+22*(s-240)
                else
                  if s<244 then
                    24147+24*(s-242)
                  else
                    24196+26*(s-244)
          else
            if s<260 then
              if s<253 then
                if s<249 then
                  if s<247 then
                    24249
                  else
                    24277+29*(s-247)
                else
                  if s<251 then
                    24336+31*(s-249)
                  else
                    24399+33*(s-251)
              else
                if s<256 then
                  if s<254 then
                    24466
                  else
                    24501+36*(s-254)
                else
                  if s<258 then
                    24574+38*(s-256)
                  else
                    24651+40*(s-258)
            else
              if s<267 then
                if s<263 then
                  if s<261 then
                    24732
                  else
                    24774+43*(s-261)
                else
                  if s<265 then
                    24861+45*(s-263)
                  else
                    24952+47*(s-265)
              else
                if s<270 then
                  if s<268 then
                    25047
                  else
                    25096+50*(s-268)
                else
                  if s<272 then
                    25197+52*(s-270)
                  else
                    25302+54*(s-272)
        else
          if s<301 then
            if s<287 then
              if s<280 then
                if s<277 then
                  if s<275 then
                    25411
                  else
                    25467+57*(s-275)
                else
                  if s<278 then
                    25582
                  else
                    25641+60*(s-278)
              else
                if s<283 then
                  if s<281 then
                    25762
                  else
                    25824+63*(s-281)
                else
                  if s<285 then
                    25951+65*(s-283)
                  else
                    26082+67*(s-285)
            else
              if s<294 then
                if s<290 then
                  if s<288 then
                    26217
                  else
                    26286+70*(s-288)
                else
                  if s<292 then
                    26427+72*(s-290)
                  else
                    26572+74*(s-292)
              else
                if s<297 then
                  if s<295 then
                    26721
                  else
                    26797+77*(s-295)
                else
                  if s<299 then
                    26952+79*(s-297)
                  else
                    27111+81*(s-299)
          else
            if s<315 then
              if s<308 then
                if s<304 then
                  if s<302 then
                    27274
                  else
                    27357+84*(s-302)
                else
                  if s<306 then
                    27526+86*(s-304)
                  else
                    27699+88*(s-306)
              else
                if s<311 then
                  if s<309 then
                    27876
                  else
                    27966+91*(s-309)
                else
                  if s<313 then
                    28149+93*(s-311)
                  else
                    28336+95*(s-313)
            else
              if s<322 then
                if s<318 then
                  if s<316 then
                    28527
                  else
                    28624+98*(s-316)
                else
                  if s<320 then
                    28821+100*(s-318)
                  else
                    29022+102*(s-320)
              else
                if s<325 then
                  if s<323 then
                    29227
                  else
                    29331+105*(s-323)
                else
                  if s<327 then
                    29542+107*(s-325)
                  else
                    29757+109*(s-327)
      else
        if s<384 then
          if s<356 then
            if s<342 then
              if s<335 then
                if s<332 then
                  if s<330 then
                    29976
                  else
                    30087+112*(s-330)
                else
                  if s<333 then
                    30312
                  else
                    30426+115*(s-333)
              else
                if s<338 then
                  if s<336 then
                    30657
                  else
                    30774+118*(s-336)
                else
                  if s<340 then
                    31011+120*(s-338)
                  else
                    31252+122*(s-340)
            else
              if s<349 then
                if s<345 then
                  if s<343 then
                    31497
                  else
                    31621+125*(s-343)
                else
                  if s<347 then
                    31872+127*(s-345)
                  else
                    32127+129*(s-347)
              else
                if s<352 then
                  if s<350 then
                    32386
                  else
                    32517+132*(s-350)
                else
                  if s<354 then
                    32782+134*(s-352)
                  else
                    33051+136*(s-354)
          else
            if s<370 then
              if s<363 then
                if s<359 then
                  if s<357 then
                    33324
                  else
                    33462+139*(s-357)
                else
                  if s<361 then
                    33741+141*(s-359)
                  else
                    34024+143*(s-361)
              else
                if s<366 then
                  if s<364 then
                    34311
                  else
                    34456+146*(s-364)
                else
                  if s<368 then
                    34749+148*(s-366)
                  else
                    35046+150*(s-368)
            else
              if s<377 then
                if s<373 then
                  if s<371 then
                    35347
                  else
                    35499+153*(s-371)
                else
                  if s<375 then
                    35806+155*(s-373)
                  else
                    36117+157*(s-375)
              else
                if s<380 then
                  if s<378 then
                    36432
                  else
                    36591+160*(s-378)
                else
                  if s<382 then
                    36912+162*(s-380)
                  else
                    37237+164*(s-382)
        else
          if s<411 then
            if s<397 then
              if s<390 then
                if s<387 then
                  if s<385 then
                    37566
                  else
                    37732+167*(s-385)
                else
                  if s<388 then
                    38067
                  else
                    38236+170*(s-388)
              else
                if s<393 then
                  if s<391 then
                    38577
                  else
                    38749+173*(s-391)
                else
                  if s<395 then
                    39096+175*(s-393)
                  else
                    39447+177*(s-395)
            else
              if s<404 then
                if s<400 then
                  if s<398 then
                    39802
                  else
                    39981+180*(s-398)
                else
                  if s<402 then
                    40342+182*(s-400)
                  else
                    40707+184*(s-402)
              else
                if s<407 then
                  if s<405 then
                    41076
                  else
                    41262+187*(s-405)
                else
                  if s<409 then
                    41637+189*(s-407)
                  else
                    42016+191*(s-409)
          else
            if s<425 then
              if s<418 then
                if s<414 then
                  if s<412 then
                    42399
                  else
                    42592+194*(s-412)
                else
                  if s<416 then
                    42981+196*(s-414)
                  else
                    43374+198*(s-416)
              else
                if s<421 then
                  if s<419 then
                    43771
                  else
                    43971+201*(s-419)
                else
                  if s<423 then
                    44374+203*(s-421)
                  else
                    44781+205*(s-423)
            else
              if s<432 then
                if s<428 then
                  if s<426 then
                    45192
                  else
                    45399+208*(s-426)
                else
                  if s<430 then
                    45816+210*(s-428)
                  else
                    46237+212*(s-430)
              else
                if s<435 then
                  if s<433 then
                    46662
                  else
                    46876+215*(s-433)
                else
                  if s<437 then
                    47307+217*(s-435)
                  else
                    47742+219*(s-437)
  else
    if s<658 then
      if s<548 then
        if s<493 then
          if s<466 then
            if s<452 then
              if s<445 then
                if s<442 then
                  if s<440 then
                    48093
                  else
                    48208+116*(s-440)
                else
                  48440+116*(s-442)
              else
                if s<448 then
                  48789+117*(s-445)
                else
                  49140+118*(s-448)
            else
              if s<459 then
                if s<455 then
                  49612+119*(s-452)
                else
                  if s<457 then
                    49969+119*(s-455)
                  else
                    50208+120*(s-457)
              else
                if s<462 then
                  if s<460 then
                    50448
                  else
                    50568+121*(s-460)
                else
                  if s<464 then
                    50810+121*(s-462)
                  else
                    51052+122*(s-464)
          else
            if s<479 then
              if s<472 then
                if s<469 then
                  51296+122*(s-466)
                else
                  51663+123*(s-469)
              else
                if s<475 then
                  52032+124*(s-472)
                else
                  if s<477 then
                    52404+124*(s-475)
                  else
                    52653+125*(s-477)
            else
              if s<486 then
                if s<482 then
                  if s<480 then
                    52903
                  else
                    53028+126*(s-480)
                else
                  if s<484 then
                    53280+126*(s-482)
                  else
                    53532+127*(s-484)
              else
                if s<489 then
                  53786+127*(s-486)
                else
                  54168+128*(s-489)
        else
          if s<520 then
            if s<506 then
              if s<499 then
                if s<496 then
                  54681+129*(s-493)
                else
                  55068+130*(s-496)
              else
                if s<502 then
                  if s<500 then
                    55458
                  else
                    55588+131*(s-500)
                else
                  if s<504 then
                    55850+131*(s-502)
                  else
                    56112+132*(s-504)
            else
              if s<513 then
                if s<509 then
                  56376+132*(s-506)
                else
                  56773+133*(s-509)
              else
                if s<516 then
                  57306+134*(s-513)
                else
                  57708+135*(s-516)
          else
            if s<534 then
              if s<527 then
                if s<523 then
                  58248+136*(s-520)
                else
                  if s<525 then
                    58656+136*(s-523)
                  else
                    58929+137*(s-525)
              else
                if s<530 then
                  if s<528 then
                    59203
                  else
                    59340+138*(s-528)
                else
                  if s<532 then
                    59616+138*(s-530)
                  else
                    59892+139*(s-532)
            else
              if s<541 then
                if s<537 then
                  60170+139*(s-534)
                else
                  60588+140*(s-537)
              else
                if s<544 then
                  61149+141*(s-541)
                else
                  61572+142*(s-544)
      else
        if s<603 then
          if s<575 then
            if s<561 then
              if s<554 then
                if s<551 then
                  62140+143*(s-548)
                else
                  if s<552 then
                    62569
                  else
                    62712+144*(s-552)
              else
                if s<557 then
                  63000+144*(s-554)
                else
                  63433+145*(s-557)
            else
              if s<568 then
                if s<564 then
                  64014+146*(s-561)
                else
                  64452+147*(s-564)
              else
                if s<571 then
                  65040+148*(s-568)
                else
                  if s<573 then
                    65484+148*(s-571)
                  else
                    65781+149*(s-573)
          else
            if s<589 then
              if s<582 then
                if s<578 then
                  if s<576 then
                    66079
                  else
                    66228+150*(s-576)
                else
                  if s<580 then
                    66528+150*(s-578)
                  else
                    66828+151*(s-580)
              else
                if s<585 then
                  67130+151*(s-582)
                else
                  67584+152*(s-585)
            else
              if s<596 then
                if s<592 then
                  68193+153*(s-589)
                else
                  68652+154*(s-592)
              else
                if s<599 then
                  69268+155*(s-596)
                else
                  if s<601 then
                    69733+155*(s-599)
                  else
                    70044+156*(s-601)
        else
          if s<630 then
            if s<616 then
              if s<609 then
                if s<606 then
                  if s<604 then
                    70356
                  else
                    70512+157*(s-604)
                else
                  70826+157*(s-606)
              else
                if s<612 then
                  71298+158*(s-609)
                else
                  71772+159*(s-612)
            else
              if s<623 then
                if s<619 then
                  72408+160*(s-616)
                else
                  if s<621 then
                    72888+160*(s-619)
                  else
                    73209+161*(s-621)
              else
                if s<626 then
                  if s<624 then
                    73531
                  else
                    73692+162*(s-624)
                else
                  if s<628 then
                    74016+162*(s-626)
                  else
                    74340+163*(s-628)
          else
            if s<644 then
              if s<637 then
                if s<633 then
                  74666+163*(s-630)
                else
                  75156+164*(s-633)
              else
                if s<640 then
                  75813+165*(s-637)
                else
                  76308+166*(s-640)
            else
              if s<651 then
                if s<647 then
                  76972+167*(s-644)
                else
                  if s<649 then
                    77473+167*(s-647)
                  else
                    77808+168*(s-649)
              else
                if s<654 then
                  if s<652 then
                    78144
                  else
                    78312+169*(s-652)
                else
                  if s<656 then
                    78650+169*(s-654)
                  else
                    78988+170*(s-656)
    else
      if s<768 then
        if s<713 then
          if s<685 then
            if s<671 then
              if s<664 then
                if s<661 then
                  79328+170*(s-658)
                else
                  79839+171*(s-661)
              else
                if s<667 then
                  80352+172*(s-664)
                else
                  if s<669 then
                    80868+172*(s-667)
                  else
                    81213+173*(s-669)
            else
              if s<678 then
                if s<674 then
                  if s<672 then
                    81559
                  else
                    81732+174*(s-672)
                else
                  if s<676 then
                    82080+174*(s-674)
                  else
                    82428+175*(s-676)
              else
                if s<681 then
                  82778+175*(s-678)
                else
                  83304+176*(s-681)
          else
            if s<699 then
              if s<692 then
                if s<688 then
                  84009+177*(s-685)
                else
                  84540+178*(s-688)
              else
                if s<695 then
                  85252+179*(s-692)
                else
                  if s<697 then
                    85789+179*(s-695)
                  else
                    86148+180*(s-697)
            else
              if s<706 then
                if s<702 then
                  if s<700 then
                    86508
                  else
                    86688+181*(s-700)
                else
                  if s<704 then
                    87050+181*(s-702)
                  else
                    87412+182*(s-704)
              else
                if s<709 then
                  87776+182*(s-706)
                else
                  88323+183*(s-709)
        else
          if s<740 then
            if s<726 then
              if s<719 then
                if s<716 then
                  89056+184*(s-713)
                else
                  89608+185*(s-716)
              else
                if s<722 then
                  if s<720 then
                    90163
                  else
                    90348+186*(s-720)
                else
                  if s<724 then
                    90720+186*(s-722)
                  else
                    91092+187*(s-724)
            else
              if s<733 then
                if s<729 then
                  91466+187*(s-726)
                else
                  92028+188*(s-729)
              else
                if s<736 then
                  92781+189*(s-733)
                else
                  93348+190*(s-736)
          else
            if s<754 then
              if s<747 then
                if s<743 then
                  94108+191*(s-740)
                else
                  if s<745 then
                    94681+191*(s-743)
                  else
                    95064+192*(s-745)
              else
                if s<750 then
                  if s<748 then
                    95448
                  else
                    95640+193*(s-748)
                else
                  if s<752 then
                    96026+193*(s-750)
                  else
                    96412+194*(s-752)
            else
              if s<761 then
                if s<757 then
                  96800+194*(s-754)
                else
                  if s<759 then
                    97383+210*(s-757)
                  else
                    97808+216*(s-759)
              else
                if s<764 then
                  if s<762 then
                    98241
                  else
                    98457+217*(s-762)
                else
                  if s<766 then
                    98891+217*(s-764)
                  else
                    99326+217*(s-766)
      else
        if s<823 then
          if s<795 then
            if s<781 then
              if s<774 then
                if s<771 then
                  if s<769 then
                    99761
                  else
                    99979+219*(s-769)
                else
                  100416+219*(s-771)
              else
                if s<777 then
                  if s<775 then
                    101073
                  else
                    101293+219*(s-775)
                else
                  if s<779 then
                    101732+221*(s-777)
                  else
                    102173+221*(s-779)
            else
              if s<788 then
                if s<784 then
                  102615+221*(s-781)
                else
                  if s<786 then
                    103278+222*(s-784)
                  else
                    103722+223*(s-786)
              else
                if s<791 then
                  104167+223*(s-788)
                else
                  if s<793 then
                    104836+223*(s-791)
                  else
                    105283+224*(s-793)
          else
            if s<809 then
              if s<802 then
                if s<798 then
                  if s<796 then
                    105731
                  else
                    105955+225*(s-796)
                else
                  if s<800 then
                    106404+225*(s-798)
                  else
                    106855+225*(s-800)
              else
                if s<805 then
                  107306+226*(s-802)
                else
                  107984+227*(s-805)
            else
              if s<816 then
                if s<812 then
                  if s<810 then
                    108892
                  else
                    109119+228*(s-810)
                else
                  if s<814 then
                    109575+228*(s-812)
                  else
                    110032+229*(s-814)
              else
                if s<819 then
                  if s<817 then
                    110489
                  else
                    110719+229*(s-817)
                else
                  if s<821 then
                    111178+229*(s-819)
                  else
                    111637+231*(s-821)
        else
          if s<850 then
            if s<836 then
              if s<829 then
                if s<826 then
                  112098+231*(s-823)
                else
                  if s<827 then
                    112791
                  else
                    113022+232*(s-827)
              else
                if s<832 then
                  113486+232*(s-829)
                else
                  114183+233*(s-832)
            else
              if s<843 then
                if s<839 then
                  if s<837 then
                    115116
                  else
                    115349+234*(s-837)
                else
                  if s<841 then
                    115817+235*(s-839)
                  else
                    116286+235*(s-841)
              else
                if s<846 then
                  if s<844 then
                    116756
                  else
                    116992+235*(s-844)
                else
                  if s<848 then
                    117463+236*(s-846)
                  else
                    117935+237*(s-848)
          else
            if s<864 then
              if s<857 then
                if s<853 then
                  if s<851 then
                    118408
                  else
                    118645+238*(s-851)
                else
                  if s<855 then
                    119120+238*(s-853)
                  else
                    119595+238*(s-855)
              else
                if s<860 then
                  if s<858 then
                    120072
                  else
                    120310+239*(s-858)
                else
                  if s<862 then
                    120788+239*(s-860)
                  else
                    121267+239*(s-862)
            else
              if s<871 then
                if s<867 then
                  if s<865 then
                    121746
                  else
                    121986+241*(s-865)
                else
                  if s<869 then
                    122467+241*(s-867)
                  else
                    122949+242*(s-869)
              else
                if s<874 then
                  123432+242*(s-871)
                else
                  if s<876 then
                    124158+243*(s-874)
                  else
                    124643+243*(s-876)

private theorem slice_0 :
    FiniteBooleanRows.slice 878 32 (row 110 values) 0=true := by decide +kernel

private theorem slice_1 :
    FiniteBooleanRows.slice 878 32 (row 110 values) 1=true := by decide +kernel

private theorem slice_2 :
    FiniteBooleanRows.slice 878 32 (row 110 values) 2=true := by decide +kernel

private theorem slice_3 :
    FiniteBooleanRows.slice 878 32 (row 110 values) 3=true := by decide +kernel

private theorem slice_4 :
    FiniteBooleanRows.slice 878 32 (row 110 values) 4=true := by decide +kernel

private theorem slice_5 :
    FiniteBooleanRows.slice 878 32 (row 110 values) 5=true := by decide +kernel

private theorem slice_6 :
    FiniteBooleanRows.slice 878 32 (row 110 values) 6=true := by decide +kernel

private theorem slice_7 :
    FiniteBooleanRows.slice 878 32 (row 110 values) 7=true := by decide +kernel

private theorem slice_8 :
    FiniteBooleanRows.slice 878 32 (row 110 values) 8=true := by decide +kernel

private theorem slice_9 :
    FiniteBooleanRows.slice 878 32 (row 110 values) 9=true := by decide +kernel

private theorem slice_10 :
    FiniteBooleanRows.slice 878 32 (row 110 values) 10=true := by decide +kernel

private theorem slice_11 :
    FiniteBooleanRows.slice 878 32 (row 110 values) 11=true := by decide +kernel

private theorem slice_12 :
    FiniteBooleanRows.slice 878 32 (row 110 values) 12=true := by decide +kernel

private theorem slice_13 :
    FiniteBooleanRows.slice 878 32 (row 110 values) 13=true := by decide +kernel

private theorem slice_14 :
    FiniteBooleanRows.slice 878 32 (row 110 values) 14=true := by decide +kernel

private theorem slice_15 :
    FiniteBooleanRows.slice 878 32 (row 110 values) 15=true := by decide +kernel

private theorem slice_16 :
    FiniteBooleanRows.slice 878 32 (row 110 values) 16=true := by decide +kernel

private theorem slice_17 :
    FiniteBooleanRows.slice 878 32 (row 110 values) 17=true := by decide +kernel

private theorem slice_18 :
    FiniteBooleanRows.slice 878 32 (row 110 values) 18=true := by decide +kernel

private theorem slice_19 :
    FiniteBooleanRows.slice 878 32 (row 110 values) 19=true := by decide +kernel

private theorem slice_20 :
    FiniteBooleanRows.slice 878 32 (row 110 values) 20=true := by decide +kernel

private theorem slice_21 :
    FiniteBooleanRows.slice 878 32 (row 110 values) 21=true := by decide +kernel

private theorem slice_22 :
    FiniteBooleanRows.slice 878 32 (row 110 values) 22=true := by decide +kernel

private theorem slice_23 :
    FiniteBooleanRows.slice 878 32 (row 110 values) 23=true := by decide +kernel

private theorem slice_24 :
    FiniteBooleanRows.slice 878 32 (row 110 values) 24=true := by decide +kernel

private theorem slice_25 :
    FiniteBooleanRows.slice 878 32 (row 110 values) 25=true := by decide +kernel

private theorem slice_26 :
    FiniteBooleanRows.slice 878 32 (row 110 values) 26=true := by decide +kernel

private theorem slice_27 :
    FiniteBooleanRows.slice 878 32 (row 110 values) 27=true := by decide +kernel

private theorem rows : (List.range (order 110+1)).all (row 110 values)=true := by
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

theorem profile : Nonempty (Profile 110) :=
  profile_from_rows 110 values rows (by decide +kernel)

#print axioms profile

end Erdos556External.Even47ProfileData110
