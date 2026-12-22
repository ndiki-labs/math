module
import all Erdos556External.Even47ProfileWitness
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini. Private profile certificate for the half-length 113. -/
namespace Erdos556External.Even47ProfileData113

open Erdos556External.Even47Numerics
open Erdos556External.Even47ProfileWitness
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def values (s : Nat) : Nat :=
  if s<451 then
    if s<225 then
      if s<112 then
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
                if s<108 then
                  if s<106 then
                    5460
                  else
                    5565+106*(s-106)
                else
                  if s<110 then
                    5778+108*(s-108)
                  else
                    5995+110*(s-110)
      else
        if s<168 then
          if s<140 then
            if s<126 then
              if s<119 then
                if s<115 then
                  if s<113 then
                    6216
                  else
                    6328+113*(s-113)
                else
                  if s<117 then
                    6555+115*(s-115)
                  else
                    6786+117*(s-117)
              else
                if s<122 then
                  if s<120 then
                    7021
                  else
                    7140+120*(s-120)
                else
                  if s<124 then
                    7381+122*(s-122)
                  else
                    7626+124*(s-124)
            else
              if s<133 then
                if s<129 then
                  if s<127 then
                    7875
                  else
                    8001+127*(s-127)
                else
                  if s<131 then
                    8256+129*(s-129)
                  else
                    8515+131*(s-131)
              else
                if s<136 then
                  if s<134 then
                    8778
                  else
                    8911+134*(s-134)
                else
                  if s<138 then
                    9180+136*(s-136)
                  else
                    9453+138*(s-138)
          else
            if s<154 then
              if s<147 then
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
                if s<150 then
                  if s<148 then
                    10731
                  else
                    10878+148*(s-148)
                else
                  if s<152 then
                    11175+150*(s-150)
                  else
                    11476+152*(s-152)
            else
              if s<161 then
                if s<157 then
                  if s<155 then
                    11781
                  else
                    11935+155*(s-155)
                else
                  if s<159 then
                    12246+157*(s-157)
                  else
                    12561+159*(s-159)
              else
                if s<164 then
                  if s<162 then
                    12880
                  else
                    13041+162*(s-162)
                else
                  if s<166 then
                    13366+164*(s-164)
                  else
                    13695+166*(s-166)
        else
          if s<196 then
            if s<182 then
              if s<175 then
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
              if s<189 then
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
            if s<210 then
              if s<203 then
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
              if s<217 then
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
                if s<221 then
                  if s<219 then
                    23436+217*(s-217)
                  else
                    23871+219*(s-219)
                else
                  if s<223 then
                    24310+221*(s-221)
                  else
                    24753+223*(s-223)
    else
      if s<338 then
        if s<281 then
          if s<253 then
            if s<239 then
              if s<232 then
                if s<228 then
                  if s<226 then
                    25200
                  else
                    25201+2*(s-226)
                else
                  if s<230 then
                    25206+4*(s-228)
                  else
                    25215+6*(s-230)
              else
                if s<235 then
                  if s<233 then
                    25228
                  else
                    25236+9*(s-233)
                else
                  if s<237 then
                    25255+11*(s-235)
                  else
                    25278+13*(s-237)
            else
              if s<246 then
                if s<242 then
                  if s<240 then
                    25305
                  else
                    25320+16*(s-240)
                else
                  if s<244 then
                    25353+18*(s-242)
                  else
                    25390+20*(s-244)
              else
                if s<249 then
                  if s<247 then
                    25431
                  else
                    25453+23*(s-247)
                else
                  if s<251 then
                    25500+25*(s-249)
                  else
                    25551+27*(s-251)
          else
            if s<267 then
              if s<260 then
                if s<256 then
                  if s<254 then
                    25606
                  else
                    25635+30*(s-254)
                else
                  if s<258 then
                    25696+32*(s-256)
                  else
                    25761+34*(s-258)
              else
                if s<263 then
                  if s<261 then
                    25830
                  else
                    25866+37*(s-261)
                else
                  if s<265 then
                    25941+39*(s-263)
                  else
                    26020+41*(s-265)
            else
              if s<274 then
                if s<270 then
                  if s<268 then
                    26103
                  else
                    26146+44*(s-268)
                else
                  if s<272 then
                    26235+46*(s-270)
                  else
                    26328+48*(s-272)
              else
                if s<277 then
                  if s<275 then
                    26425
                  else
                    26475+51*(s-275)
                else
                  if s<279 then
                    26578+53*(s-277)
                  else
                    26685+55*(s-279)
        else
          if s<309 then
            if s<295 then
              if s<288 then
                if s<284 then
                  if s<282 then
                    26796
                  else
                    26853+58*(s-282)
                else
                  if s<286 then
                    26970+60*(s-284)
                  else
                    27091+62*(s-286)
              else
                if s<291 then
                  if s<289 then
                    27216
                  else
                    27280+65*(s-289)
                else
                  if s<293 then
                    27411+67*(s-291)
                  else
                    27546+69*(s-293)
            else
              if s<302 then
                if s<298 then
                  if s<296 then
                    27685
                  else
                    27756+72*(s-296)
                else
                  if s<300 then
                    27901+74*(s-298)
                  else
                    28050+76*(s-300)
              else
                if s<305 then
                  if s<303 then
                    28203
                  else
                    28281+79*(s-303)
                else
                  if s<307 then
                    28440+81*(s-305)
                  else
                    28603+83*(s-307)
          else
            if s<323 then
              if s<316 then
                if s<312 then
                  if s<310 then
                    28770
                  else
                    28855+86*(s-310)
                else
                  if s<314 then
                    29028+88*(s-312)
                  else
                    29205+90*(s-314)
              else
                if s<319 then
                  if s<317 then
                    29386
                  else
                    29478+93*(s-317)
                else
                  if s<321 then
                    29665+95*(s-319)
                  else
                    29856+97*(s-321)
            else
              if s<330 then
                if s<326 then
                  if s<324 then
                    30051
                  else
                    30150+100*(s-324)
                else
                  if s<328 then
                    30351+102*(s-326)
                  else
                    30556+104*(s-328)
              else
                if s<334 then
                  if s<332 then
                    30765+106*(s-330)
                  else
                    30978+108*(s-332)
                else
                  if s<336 then
                    31195+110*(s-334)
                  else
                    31416+112*(s-336)
      else
        if s<394 then
          if s<366 then
            if s<352 then
              if s<345 then
                if s<341 then
                  if s<339 then
                    31641
                  else
                    31755+115*(s-339)
                else
                  if s<343 then
                    31986+117*(s-341)
                  else
                    32221+119*(s-343)
              else
                if s<348 then
                  if s<346 then
                    32460
                  else
                    32581+122*(s-346)
                else
                  if s<350 then
                    32826+124*(s-348)
                  else
                    33075+126*(s-350)
            else
              if s<359 then
                if s<355 then
                  if s<353 then
                    33328
                  else
                    33456+129*(s-353)
                else
                  if s<357 then
                    33715+131*(s-355)
                  else
                    33978+133*(s-357)
              else
                if s<362 then
                  if s<360 then
                    34245
                  else
                    34380+136*(s-360)
                else
                  if s<364 then
                    34653+138*(s-362)
                  else
                    34930+140*(s-364)
          else
            if s<380 then
              if s<373 then
                if s<369 then
                  if s<367 then
                    35211
                  else
                    35353+143*(s-367)
                else
                  if s<371 then
                    35640+145*(s-369)
                  else
                    35931+147*(s-371)
              else
                if s<376 then
                  if s<374 then
                    36226
                  else
                    36375+150*(s-374)
                else
                  if s<378 then
                    36676+152*(s-376)
                  else
                    36981+154*(s-378)
            else
              if s<387 then
                if s<383 then
                  if s<381 then
                    37290
                  else
                    37446+157*(s-381)
                else
                  if s<385 then
                    37761+159*(s-383)
                  else
                    38080+161*(s-385)
              else
                if s<390 then
                  if s<388 then
                    38403
                  else
                    38566+164*(s-388)
                else
                  if s<392 then
                    38895+166*(s-390)
                  else
                    39228+168*(s-392)
        else
          if s<422 then
            if s<408 then
              if s<401 then
                if s<397 then
                  if s<395 then
                    39565
                  else
                    39735+171*(s-395)
                else
                  if s<399 then
                    40078+173*(s-397)
                  else
                    40425+175*(s-399)
              else
                if s<404 then
                  if s<402 then
                    40776
                  else
                    40953+178*(s-402)
                else
                  if s<406 then
                    41310+180*(s-404)
                  else
                    41671+182*(s-406)
            else
              if s<415 then
                if s<411 then
                  if s<409 then
                    42036
                  else
                    42220+185*(s-409)
                else
                  if s<413 then
                    42591+187*(s-411)
                  else
                    42966+189*(s-413)
              else
                if s<418 then
                  if s<416 then
                    43345
                  else
                    43536+192*(s-416)
                else
                  if s<420 then
                    43921+194*(s-418)
                  else
                    44310+196*(s-420)
          else
            if s<436 then
              if s<429 then
                if s<425 then
                  if s<423 then
                    44703
                  else
                    44901+199*(s-423)
                else
                  if s<427 then
                    45300+201*(s-425)
                  else
                    45703+203*(s-427)
              else
                if s<432 then
                  if s<430 then
                    46110
                  else
                    46315+206*(s-430)
                else
                  if s<434 then
                    46728+208*(s-432)
                  else
                    47145+210*(s-434)
            else
              if s<443 then
                if s<439 then
                  if s<437 then
                    47566
                  else
                    47778+213*(s-437)
                else
                  if s<441 then
                    48205+215*(s-439)
                  else
                    48636+217*(s-441)
              else
                if s<447 then
                  if s<445 then
                    49071+219*(s-443)
                  else
                    49510+221*(s-445)
                else
                  if s<449 then
                    49953+223*(s-447)
                  else
                    50400+225*(s-449)
  else
    if s<676 then
      if s<563 then
        if s<507 then
          if s<479 then
            if s<465 then
              if s<458 then
                if s<454 then
                  if s<452 then
                    50751
                  else
                    50869+119*(s-452)
                else
                  if s<456 then
                    51107+119*(s-454)
                  else
                    51345+120*(s-456)
              else
                if s<461 then
                  51585+120*(s-458)
                else
                  51946+121*(s-461)
            else
              if s<472 then
                if s<468 then
                  52431+122*(s-465)
                else
                  52797+123*(s-468)
              else
                if s<475 then
                  53289+124*(s-472)
                else
                  if s<477 then
                    53661+124*(s-475)
                  else
                    53910+125*(s-477)
          else
            if s<493 then
              if s<486 then
                if s<482 then
                  if s<480 then
                    54160
                  else
                    54285+126*(s-480)
                else
                  if s<484 then
                    54537+126*(s-482)
                  else
                    54789+127*(s-484)
              else
                if s<489 then
                  55043+127*(s-486)
                else
                  55425+128*(s-489)
            else
              if s<500 then
                if s<496 then
                  55938+129*(s-493)
                else
                  56325+130*(s-496)
              else
                if s<503 then
                  56845+131*(s-500)
                else
                  if s<505 then
                    57238+131*(s-503)
                  else
                    57501+132*(s-505)
        else
          if s<535 then
            if s<521 then
              if s<514 then
                if s<510 then
                  if s<508 then
                    57765
                  else
                    57897+133*(s-508)
                else
                  if s<512 then
                    58163+133*(s-510)
                  else
                    58429+134*(s-512)
              else
                if s<517 then
                  58697+134*(s-514)
                else
                  59100+135*(s-517)
            else
              if s<528 then
                if s<524 then
                  59641+136*(s-521)
                else
                  60049+137*(s-524)
              else
                if s<531 then
                  60597+138*(s-528)
                else
                  if s<533 then
                    61011+138*(s-531)
                  else
                    61288+139*(s-533)
          else
            if s<549 then
              if s<542 then
                if s<538 then
                  if s<536 then
                    61566
                  else
                    61705+140*(s-536)
                else
                  if s<540 then
                    61985+140*(s-538)
                  else
                    62265+141*(s-540)
              else
                if s<545 then
                  62547+141*(s-542)
                else
                  62971+142*(s-545)
            else
              if s<556 then
                if s<552 then
                  63540+143*(s-549)
                else
                  63969+144*(s-552)
              else
                if s<559 then
                  64545+145*(s-556)
                else
                  if s<561 then
                    64980+145*(s-559)
                  else
                    65271+146*(s-561)
      else
        if s<619 then
          if s<591 then
            if s<577 then
              if s<570 then
                if s<566 then
                  if s<564 then
                    65563
                  else
                    65709+147*(s-564)
                else
                  if s<568 then
                    66003+147*(s-566)
                  else
                    66297+148*(s-568)
              else
                if s<573 then
                  66593+148*(s-570)
                else
                  67038+149*(s-573)
            else
              if s<584 then
                if s<580 then
                  67635+150*(s-577)
                else
                  68085+151*(s-580)
              else
                if s<587 then
                  68689+152*(s-584)
                else
                  if s<589 then
                    69145+152*(s-587)
                  else
                    69450+153*(s-589)
          else
            if s<605 then
              if s<598 then
                if s<594 then
                  if s<592 then
                    69756
                  else
                    69909+154*(s-592)
                else
                  if s<596 then
                    70217+154*(s-594)
                  else
                    70525+155*(s-596)
              else
                if s<601 then
                  70835+155*(s-598)
                else
                  71301+156*(s-601)
            else
              if s<612 then
                if s<608 then
                  71926+157*(s-605)
                else
                  72397+158*(s-608)
              else
                if s<615 then
                  73029+159*(s-612)
                else
                  if s<617 then
                    73506+159*(s-615)
                  else
                    73825+160*(s-617)
        else
          if s<647 then
            if s<633 then
              if s<626 then
                if s<622 then
                  if s<620 then
                    74145
                  else
                    74305+161*(s-620)
                else
                  if s<624 then
                    74627+161*(s-622)
                  else
                    74949+162*(s-624)
              else
                if s<629 then
                  75273+162*(s-626)
                else
                  75760+163*(s-629)
            else
              if s<640 then
                if s<636 then
                  76413+164*(s-633)
                else
                  76905+165*(s-636)
              else
                if s<643 then
                  77565+166*(s-640)
                else
                  if s<645 then
                    78063+166*(s-643)
                  else
                    78396+167*(s-645)
          else
            if s<661 then
              if s<654 then
                if s<650 then
                  if s<648 then
                    78730
                  else
                    78897+168*(s-648)
                else
                  if s<652 then
                    79233+168*(s-650)
                  else
                    79569+169*(s-652)
              else
                if s<657 then
                  79907+169*(s-654)
                else
                  80415+170*(s-657)
            else
              if s<668 then
                if s<664 then
                  81096+171*(s-661)
                else
                  81609+172*(s-664)
              else
                if s<672 then
                  82297+173*(s-668)
                else
                  82989+174*(s-672)
    else
      if s<789 then
        if s<732 then
          if s<704 then
            if s<690 then
              if s<683 then
                if s<679 then
                  83685+175*(s-676)
                else
                  if s<681 then
                    84210+175*(s-679)
                  else
                    84561+176*(s-681)
              else
                if s<686 then
                  if s<684 then
                    84913
                  else
                    85089+177*(s-684)
                else
                  if s<688 then
                    85443+177*(s-686)
                  else
                    85797+178*(s-688)
            else
              if s<697 then
                if s<693 then
                  86153+178*(s-690)
                else
                  86688+179*(s-693)
              else
                if s<700 then
                  87405+180*(s-697)
                else
                  87945+181*(s-700)
          else
            if s<718 then
              if s<711 then
                if s<707 then
                  88669+182*(s-704)
                else
                  if s<709 then
                    89215+182*(s-707)
                  else
                    89580+183*(s-709)
              else
                if s<714 then
                  if s<712 then
                    89946
                  else
                    90129+184*(s-712)
                else
                  if s<716 then
                    90497+184*(s-714)
                  else
                    90865+185*(s-716)
            else
              if s<725 then
                if s<721 then
                  91235+185*(s-718)
                else
                  91791+186*(s-721)
              else
                if s<728 then
                  92536+187*(s-725)
                else
                  93097+188*(s-728)
        else
          if s<760 then
            if s<746 then
              if s<739 then
                if s<735 then
                  93849+189*(s-732)
                else
                  if s<737 then
                    94416+189*(s-735)
                  else
                    94795+190*(s-737)
              else
                if s<742 then
                  if s<740 then
                    95175
                  else
                    95365+191*(s-740)
                else
                  if s<744 then
                    95747+191*(s-742)
                  else
                    96129+192*(s-744)
            else
              if s<753 then
                if s<749 then
                  96513+192*(s-746)
                else
                  97090+193*(s-749)
              else
                if s<756 then
                  97863+194*(s-753)
                else
                  98445+195*(s-756)
          else
            if s<774 then
              if s<767 then
                if s<763 then
                  99225+196*(s-760)
                else
                  if s<765 then
                    99813+196*(s-763)
                  else
                    100206+197*(s-765)
              else
                if s<770 then
                  if s<768 then
                    100600
                  else
                    100797+198*(s-768)
                else
                  if s<772 then
                    101193+198*(s-770)
                  else
                    101589+199*(s-772)
            else
              if s<781 then
                if s<777 then
                  if s<775 then
                    101987
                  else
                    102186+217*(s-775)
                else
                  if s<779 then
                    102625+221*(s-777)
                  else
                    103067+222*(s-779)
              else
                if s<785 then
                  if s<783 then
                    103511+222*(s-781)
                  else
                    103956+223*(s-783)
                else
                  if s<787 then
                    104401+224*(s-785)
                  else
                    104848+224*(s-787)
      else
        if s<845 then
          if s<817 then
            if s<803 then
              if s<796 then
                if s<792 then
                  if s<790 then
                    105295
                  else
                    105520+224*(s-790)
                else
                  105968+225*(s-792)
              else
                if s<799 then
                  if s<797 then
                    106869
                  else
                    107094+226*(s-797)
                else
                  if s<801 then
                    107547+226*(s-799)
                  else
                    107999+227*(s-801)
            else
              if s<810 then
                if s<806 then
                  if s<804 then
                    108453
                  else
                    108681+227*(s-804)
                else
                  109136+228*(s-806)
              else
                if s<813 then
                  110049+229*(s-810)
                else
                  if s<815 then
                    110737+229*(s-813)
                  else
                    111196+230*(s-815)
          else
            if s<831 then
              if s<824 then
                if s<820 then
                  if s<818 then
                    111656
                  else
                    111887+230*(s-818)
                else
                  if s<822 then
                    112348+232*(s-820)
                  else
                    112811+232*(s-822)
              else
                if s<827 then
                  if s<825 then
                    113274
                  else
                    113507+232*(s-825)
                else
                  if s<829 then
                    113971+233*(s-827)
                  else
                    114437+234*(s-829)
            else
              if s<838 then
                if s<834 then
                  114904+234*(s-831)
                else
                  if s<836 then
                    115606+234*(s-834)
                  else
                    116075+235*(s-836)
              else
                if s<841 then
                  if s<839 then
                    116545
                  else
                    116780+236*(s-839)
                else
                  if s<843 then
                    117251+236*(s-841)
                  else
                    117724+236*(s-843)
        else
          if s<873 then
            if s<859 then
              if s<852 then
                if s<848 then
                  118197+237*(s-845)
                else
                  118908+238*(s-848)
              else
                if s<855 then
                  if s<853 then
                    119860
                  else
                    120099+238*(s-853)
                else
                  if s<857 then
                    120576+239*(s-855)
                  else
                    121055+240*(s-857)
            else
              if s<866 then
                if s<862 then
                  121535+240*(s-859)
                else
                  if s<864 then
                    122256+240*(s-862)
                  else
                    122737+242*(s-864)
              else
                if s<869 then
                  123220+242*(s-866)
                else
                  if s<871 then
                    123946+243*(s-869)
                  else
                    124431+243*(s-871)
          else
            if s<887 then
              if s<880 then
                if s<876 then
                  if s<874 then
                    124917
                  else
                    125161+243*(s-874)
                else
                  if s<878 then
                    125648+244*(s-876)
                  else
                    126136+245*(s-878)
              else
                if s<883 then
                  if s<881 then
                    126625
                  else
                    126870+246*(s-881)
                else
                  if s<885 then
                    127361+246*(s-883)
                  else
                    127852+247*(s-885)
            else
              if s<894 then
                if s<890 then
                  if s<888 then
                    128345
                  else
                    128591+247*(s-888)
                else
                  if s<892 then
                    129085+247*(s-890)
                  else
                    129580+248*(s-892)
              else
                if s<898 then
                  if s<896 then
                    130076+248*(s-894)
                  else
                    130572+249*(s-896)
                else
                  if s<900 then
                    131070+249*(s-898)
                  else
                    131568+250*(s-900)

private theorem slice_0 :
    FiniteBooleanRows.slice 902 32 (row 113 values) 0=true := by decide +kernel

private theorem slice_1 :
    FiniteBooleanRows.slice 902 32 (row 113 values) 1=true := by decide +kernel

private theorem slice_2 :
    FiniteBooleanRows.slice 902 32 (row 113 values) 2=true := by decide +kernel

private theorem slice_3 :
    FiniteBooleanRows.slice 902 32 (row 113 values) 3=true := by decide +kernel

private theorem slice_4 :
    FiniteBooleanRows.slice 902 32 (row 113 values) 4=true := by decide +kernel

private theorem slice_5 :
    FiniteBooleanRows.slice 902 32 (row 113 values) 5=true := by decide +kernel

private theorem slice_6 :
    FiniteBooleanRows.slice 902 32 (row 113 values) 6=true := by decide +kernel

private theorem slice_7 :
    FiniteBooleanRows.slice 902 32 (row 113 values) 7=true := by decide +kernel

private theorem slice_8 :
    FiniteBooleanRows.slice 902 32 (row 113 values) 8=true := by decide +kernel

private theorem slice_9 :
    FiniteBooleanRows.slice 902 32 (row 113 values) 9=true := by decide +kernel

private theorem slice_10 :
    FiniteBooleanRows.slice 902 32 (row 113 values) 10=true := by decide +kernel

private theorem slice_11 :
    FiniteBooleanRows.slice 902 32 (row 113 values) 11=true := by decide +kernel

private theorem slice_12 :
    FiniteBooleanRows.slice 902 32 (row 113 values) 12=true := by decide +kernel

private theorem slice_13 :
    FiniteBooleanRows.slice 902 32 (row 113 values) 13=true := by decide +kernel

private theorem slice_14 :
    FiniteBooleanRows.slice 902 32 (row 113 values) 14=true := by decide +kernel

private theorem slice_15 :
    FiniteBooleanRows.slice 902 32 (row 113 values) 15=true := by decide +kernel

private theorem slice_16 :
    FiniteBooleanRows.slice 902 32 (row 113 values) 16=true := by decide +kernel

private theorem slice_17 :
    FiniteBooleanRows.slice 902 32 (row 113 values) 17=true := by decide +kernel

private theorem slice_18 :
    FiniteBooleanRows.slice 902 32 (row 113 values) 18=true := by decide +kernel

private theorem slice_19 :
    FiniteBooleanRows.slice 902 32 (row 113 values) 19=true := by decide +kernel

private theorem slice_20 :
    FiniteBooleanRows.slice 902 32 (row 113 values) 20=true := by decide +kernel

private theorem slice_21 :
    FiniteBooleanRows.slice 902 32 (row 113 values) 21=true := by decide +kernel

private theorem slice_22 :
    FiniteBooleanRows.slice 902 32 (row 113 values) 22=true := by decide +kernel

private theorem slice_23 :
    FiniteBooleanRows.slice 902 32 (row 113 values) 23=true := by decide +kernel

private theorem slice_24 :
    FiniteBooleanRows.slice 902 32 (row 113 values) 24=true := by decide +kernel

private theorem slice_25 :
    FiniteBooleanRows.slice 902 32 (row 113 values) 25=true := by decide +kernel

private theorem slice_26 :
    FiniteBooleanRows.slice 902 32 (row 113 values) 26=true := by decide +kernel

private theorem slice_27 :
    FiniteBooleanRows.slice 902 32 (row 113 values) 27=true := by decide +kernel

private theorem slice_28 :
    FiniteBooleanRows.slice 902 32 (row 113 values) 28=true := by decide +kernel

private theorem rows : (List.range (order 113+1)).all (row 113 values)=true := by
  apply FiniteBooleanRows.of_slices (width := 32) (by decide)
  intro i within
  change i<29 at within
  have possible : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14
    ∨ i=15 ∨ i=16 ∨ i=17 ∨ i=18 ∨ i=19 ∨ i=20 ∨ i=21 ∨ i=22 ∨ i=23 ∨ i=24 ∨ i=25 ∨ i=26 ∨ i=27 ∨
    i=28 := by omega
  rcases possible with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact slice_28

theorem profile : Nonempty (Profile 113) :=
  profile_from_rows 113 values rows (by decide +kernel)

#print axioms profile

end Erdos556External.Even47ProfileData113
