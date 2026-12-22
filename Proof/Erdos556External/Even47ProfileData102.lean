module
import all Erdos556External.Even47ProfileWitness
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini. Private profile certificate for the half-length 102. -/
namespace Erdos556External.Even47ProfileData102

open Erdos556External.Even47Numerics
open Erdos556External.Even47ProfileWitness
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def values (s : Nat) : Nat :=
  if s<407 then
    if s<203 then
      if s<101 then
        if s<50 then
          if s<25 then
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
                  if s<23 then
                    210+21*(s-21)
                  else
                    253+23*(s-23)
          else
            if s<37 then
              if s<31 then
                if s<28 then
                  if s<26 then
                    300
                  else
                    325+26*(s-26)
                else
                  if s<29 then
                    378
                  else
                    406+29*(s-29)
              else
                if s<34 then
                  if s<32 then
                    465
                  else
                    496+32*(s-32)
                else
                  if s<35 then
                    561
                  else
                    595+35*(s-35)
            else
              if s<43 then
                if s<40 then
                  if s<38 then
                    666
                  else
                    703+38*(s-38)
                else
                  if s<41 then
                    780
                  else
                    820+41*(s-41)
              else
                if s<46 then
                  if s<44 then
                    903
                  else
                    946+44*(s-44)
                else
                  if s<48 then
                    1035+46*(s-46)
                  else
                    1128+48*(s-48)
        else
          if s<75 then
            if s<62 then
              if s<56 then
                if s<53 then
                  if s<51 then
                    1225
                  else
                    1275+51*(s-51)
                else
                  if s<54 then
                    1378
                  else
                    1431+54*(s-54)
              else
                if s<59 then
                  if s<57 then
                    1540
                  else
                    1596+57*(s-57)
                else
                  if s<60 then
                    1711
                  else
                    1770+60*(s-60)
            else
              if s<68 then
                if s<65 then
                  if s<63 then
                    1891
                  else
                    1953+63*(s-63)
                else
                  if s<66 then
                    2080
                  else
                    2145+66*(s-66)
              else
                if s<71 then
                  if s<69 then
                    2278
                  else
                    2346+69*(s-69)
                else
                  if s<73 then
                    2485+71*(s-71)
                  else
                    2628+73*(s-73)
          else
            if s<88 then
              if s<81 then
                if s<78 then
                  if s<76 then
                    2775
                  else
                    2850+76*(s-76)
                else
                  if s<79 then
                    3003
                  else
                    3081+79*(s-79)
              else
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
              if s<94 then
                if s<91 then
                  if s<89 then
                    3828
                  else
                    3916+89*(s-89)
                else
                  if s<92 then
                    4095
                  else
                    4186+92*(s-92)
              else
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
        if s<152 then
          if s<126 then
            if s<113 then
              if s<107 then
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
              if s<119 then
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
            if s<139 then
              if s<132 then
                if s<129 then
                  if s<127 then
                    7875
                  else
                    8001+127*(s-127)
                else
                  if s<130 then
                    8256
                  else
                    8385+130*(s-130)
              else
                if s<135 then
                  if s<133 then
                    8646
                  else
                    8778+133*(s-133)
                else
                  if s<137 then
                    9045+135*(s-135)
                  else
                    9316+137*(s-137)
            else
              if s<145 then
                if s<142 then
                  if s<140 then
                    9591
                  else
                    9730+140*(s-140)
                else
                  if s<143 then
                    10011
                  else
                    10153+143*(s-143)
              else
                if s<148 then
                  if s<146 then
                    10440
                  else
                    10585+146*(s-146)
                else
                  if s<150 then
                    10878+148*(s-148)
                  else
                    11175+150*(s-150)
        else
          if s<177 then
            if s<164 then
              if s<158 then
                if s<155 then
                  if s<153 then
                    11476
                  else
                    11628+153*(s-153)
                else
                  if s<156 then
                    11935
                  else
                    12090+156*(s-156)
              else
                if s<161 then
                  if s<159 then
                    12403
                  else
                    12561+159*(s-159)
                else
                  if s<162 then
                    12880
                  else
                    13041+162*(s-162)
            else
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
            if s<190 then
              if s<183 then
                if s<180 then
                  if s<178 then
                    15576
                  else
                    15753+178*(s-178)
                else
                  if s<181 then
                    16110
                  else
                    16290+181*(s-181)
              else
                if s<186 then
                  if s<184 then
                    16653
                  else
                    16836+184*(s-184)
                else
                  if s<188 then
                    17205+186*(s-186)
                  else
                    17578+188*(s-188)
            else
              if s<196 then
                if s<193 then
                  if s<191 then
                    17955
                  else
                    18145+191*(s-191)
                else
                  if s<194 then
                    18528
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
      if s<305 then
        if s<254 then
          if s<228 then
            if s<215 then
              if s<209 then
                if s<206 then
                  if s<204 then
                    20503
                  else
                    20504+2*(s-204)
                else
                  if s<207 then
                    20509
                  else
                    20513+5*(s-207)
              else
                if s<212 then
                  if s<210 then
                    20524
                  else
                    20531+8*(s-210)
                else
                  if s<213 then
                    20548
                  else
                    20558+11*(s-213)
            else
              if s<221 then
                if s<218 then
                  if s<216 then
                    20581
                  else
                    20594+14*(s-216)
                else
                  if s<219 then
                    20623
                  else
                    20639+17*(s-219)
              else
                if s<224 then
                  if s<222 then
                    20674
                  else
                    20693+20*(s-222)
                else
                  if s<226 then
                    20734+22*(s-224)
                  else
                    20779+24*(s-226)
          else
            if s<241 then
              if s<234 then
                if s<231 then
                  if s<229 then
                    20828
                  else
                    20854+27*(s-229)
                else
                  if s<232 then
                    20909
                  else
                    20938+30*(s-232)
              else
                if s<237 then
                  if s<235 then
                    20999
                  else
                    21031+33*(s-235)
                else
                  if s<239 then
                    21098+35*(s-237)
                  else
                    21169+37*(s-239)
            else
              if s<247 then
                if s<244 then
                  if s<242 then
                    21244
                  else
                    21283+40*(s-242)
                else
                  if s<245 then
                    21364
                  else
                    21406+43*(s-245)
              else
                if s<250 then
                  if s<248 then
                    21493
                  else
                    21538+46*(s-248)
                else
                  if s<252 then
                    21631+48*(s-250)
                  else
                    21728+50*(s-252)
        else
          if s<279 then
            if s<266 then
              if s<260 then
                if s<257 then
                  if s<255 then
                    21829
                  else
                    21881+53*(s-255)
                else
                  if s<258 then
                    21988
                  else
                    22043+56*(s-258)
              else
                if s<263 then
                  if s<261 then
                    22156
                  else
                    22214+59*(s-261)
                else
                  if s<264 then
                    22333
                  else
                    22394+62*(s-264)
            else
              if s<272 then
                if s<269 then
                  if s<267 then
                    22519
                  else
                    22583+65*(s-267)
                else
                  if s<270 then
                    22714
                  else
                    22781+68*(s-270)
              else
                if s<275 then
                  if s<273 then
                    22918
                  else
                    22988+71*(s-273)
                else
                  if s<277 then
                    23131+73*(s-275)
                  else
                    23278+75*(s-277)
          else
            if s<292 then
              if s<285 then
                if s<282 then
                  if s<280 then
                    23429
                  else
                    23506+78*(s-280)
                else
                  if s<283 then
                    23663
                  else
                    23743+81*(s-283)
              else
                if s<288 then
                  if s<286 then
                    23906
                  else
                    23989+84*(s-286)
                else
                  if s<290 then
                    24158+86*(s-288)
                  else
                    24331+88*(s-290)
            else
              if s<298 then
                if s<295 then
                  if s<293 then
                    24508
                  else
                    24598+91*(s-293)
                else
                  if s<296 then
                    24781
                  else
                    24874+94*(s-296)
              else
                if s<301 then
                  if s<299 then
                    25063
                  else
                    25159+97*(s-299)
                else
                  if s<303 then
                    25354+99*(s-301)
                  else
                    25553+101*(s-303)
      else
        if s<356 then
          if s<330 then
            if s<317 then
              if s<311 then
                if s<308 then
                  if s<306 then
                    25756
                  else
                    25859+104*(s-306)
                else
                  if s<309 then
                    26068
                  else
                    26174+107*(s-309)
              else
                if s<314 then
                  if s<312 then
                    26389
                  else
                    26498+110*(s-312)
                else
                  if s<315 then
                    26719
                  else
                    26831+113*(s-315)
            else
              if s<323 then
                if s<320 then
                  if s<318 then
                    27058
                  else
                    27173+116*(s-318)
                else
                  if s<321 then
                    27406
                  else
                    27524+119*(s-321)
              else
                if s<326 then
                  if s<324 then
                    27763
                  else
                    27884+122*(s-324)
                else
                  if s<328 then
                    28129+124*(s-326)
                  else
                    28378+126*(s-328)
          else
            if s<343 then
              if s<336 then
                if s<333 then
                  if s<331 then
                    28631
                  else
                    28759+129*(s-331)
                else
                  if s<334 then
                    29018
                  else
                    29149+132*(s-334)
              else
                if s<339 then
                  if s<337 then
                    29414
                  else
                    29548+135*(s-337)
                else
                  if s<341 then
                    29819+137*(s-339)
                  else
                    30094+139*(s-341)
            else
              if s<349 then
                if s<346 then
                  if s<344 then
                    30373
                  else
                    30514+142*(s-344)
                else
                  if s<347 then
                    30799
                  else
                    30943+145*(s-347)
              else
                if s<352 then
                  if s<350 then
                    31234
                  else
                    31381+148*(s-350)
                else
                  if s<354 then
                    31678+150*(s-352)
                  else
                    31979+152*(s-354)
        else
          if s<381 then
            if s<368 then
              if s<362 then
                if s<359 then
                  if s<357 then
                    32284
                  else
                    32438+155*(s-357)
                else
                  if s<360 then
                    32749
                  else
                    32906+158*(s-360)
              else
                if s<365 then
                  if s<363 then
                    33223
                  else
                    33383+161*(s-363)
                else
                  if s<366 then
                    33706
                  else
                    33869+164*(s-366)
            else
              if s<374 then
                if s<371 then
                  if s<369 then
                    34198
                  else
                    34364+167*(s-369)
                else
                  if s<372 then
                    34699
                  else
                    34868+170*(s-372)
              else
                if s<377 then
                  if s<375 then
                    35209
                  else
                    35381+173*(s-375)
                else
                  if s<379 then
                    35728+175*(s-377)
                  else
                    36079+177*(s-379)
          else
            if s<394 then
              if s<387 then
                if s<384 then
                  if s<382 then
                    36434
                  else
                    36613+180*(s-382)
                else
                  if s<385 then
                    36974
                  else
                    37156+183*(s-385)
              else
                if s<390 then
                  if s<388 then
                    37523
                  else
                    37708+186*(s-388)
                else
                  if s<392 then
                    38081+188*(s-390)
                  else
                    38458+190*(s-392)
            else
              if s<400 then
                if s<397 then
                  if s<395 then
                    38839
                  else
                    39031+193*(s-395)
                else
                  if s<398 then
                    39418
                  else
                    39613+196*(s-398)
              else
                if s<403 then
                  if s<401 then
                    40006
                  else
                    40204+199*(s-401)
                else
                  if s<405 then
                    40603+201*(s-403)
                  else
                    41006+203*(s-405)
  else
    if s<610 then
      if s<508 then
        if s<457 then
          if s<432 then
            if s<419 then
              if s<413 then
                if s<410 then
                  if s<408 then
                    41357
                  else
                    41464+108*(s-408)
                else
                  41680+108*(s-410)
              else
                if s<416 then
                  42005+109*(s-413)
                else
                  42332+110*(s-416)
            else
              if s<425 then
                if s<422 then
                  if s<420 then
                    42662
                  else
                    42772+111*(s-420)
                else
                  42994+111*(s-422)
              else
                if s<428 then
                  43328+112*(s-425)
                else
                  43664+113*(s-428)
          else
            if s<444 then
              if s<438 then
                if s<435 then
                  44116+114*(s-432)
                else
                  if s<436 then
                    44458
                  else
                    44572+115*(s-436)
              else
                if s<441 then
                  44802+115*(s-438)
                else
                  45148+116*(s-441)
            else
              if s<450 then
                if s<447 then
                  45496+117*(s-444)
                else
                  if s<448 then
                    45847
                  else
                    45964+118*(s-448)
              else
                if s<453 then
                  46200+118*(s-450)
                else
                  46555+119*(s-453)
        else
          if s<482 then
            if s<469 then
              if s<463 then
                if s<460 then
                  47032+120*(s-457)
                else
                  47392+121*(s-460)
              else
                if s<466 then
                  if s<464 then
                    47755
                  else
                    47876+122*(s-464)
                else
                  48120+122*(s-466)
            else
              if s<475 then
                if s<472 then
                  48487+123*(s-469)
                else
                  48856+124*(s-472)
              else
                if s<478 then
                  if s<476 then
                    49228
                  else
                    49352+125*(s-476)
                else
                  if s<480 then
                    49602+125*(s-478)
                  else
                    49852+126*(s-480)
          else
            if s<495 then
              if s<488 then
                if s<485 then
                  50104+126*(s-482)
                else
                  50483+127*(s-485)
              else
                if s<491 then
                  50864+128*(s-488)
                else
                  if s<493 then
                    51248+128*(s-491)
                  else
                    51505+129*(s-493)
            else
              if s<501 then
                if s<498 then
                  if s<496 then
                    51763
                  else
                    51892+130*(s-496)
                else
                  52152+130*(s-498)
              else
                if s<504 then
                  52543+131*(s-501)
                else
                  52936+132*(s-504)
      else
        if s<559 then
          if s<533 then
            if s<520 then
              if s<514 then
                if s<511 then
                  53464+133*(s-508)
                else
                  if s<512 then
                    53863
                  else
                    53996+134*(s-512)
              else
                if s<517 then
                  54264+134*(s-514)
                else
                  54667+135*(s-517)
            else
              if s<526 then
                if s<523 then
                  55072+136*(s-520)
                else
                  if s<524 then
                    55480
                  else
                    55616+137*(s-524)
              else
                if s<529 then
                  55890+137*(s-526)
                else
                  56302+138*(s-529)
          else
            if s<546 then
              if s<539 then
                if s<536 then
                  56855+139*(s-533)
                else
                  57272+140*(s-536)
              else
                if s<542 then
                  if s<540 then
                    57692
                  else
                    57832+141*(s-540)
                else
                  if s<544 then
                    58114+141*(s-542)
                  else
                    58396+142*(s-544)
            else
              if s<552 then
                if s<549 then
                  58680+142*(s-546)
                else
                  59107+143*(s-549)
              else
                if s<555 then
                  59536+144*(s-552)
                else
                  if s<557 then
                    59968+144*(s-555)
                  else
                    60257+145*(s-557)
        else
          if s<584 then
            if s<571 then
              if s<565 then
                if s<562 then
                  if s<560 then
                    60547
                  else
                    60692+146*(s-560)
                else
                  60984+146*(s-562)
              else
                if s<568 then
                  61423+147*(s-565)
                else
                  61864+148*(s-568)
            else
              if s<577 then
                if s<574 then
                  if s<572 then
                    62308
                  else
                    62456+149*(s-572)
                else
                  62754+149*(s-574)
              else
                if s<580 then
                  63202+150*(s-577)
                else
                  63652+151*(s-580)
          else
            if s<597 then
              if s<590 then
                if s<587 then
                  64256+152*(s-584)
                else
                  if s<588 then
                    64712
                  else
                    64864+153*(s-588)
              else
                if s<593 then
                  65170+153*(s-590)
                else
                  65630+154*(s-593)
            else
              if s<603 then
                if s<600 then
                  66247+155*(s-597)
                else
                  66712+156*(s-600)
              else
                if s<606 then
                  if s<604 then
                    67180
                  else
                    67336+157*(s-604)
                else
                  if s<608 then
                    67650+157*(s-606)
                  else
                    67964+158*(s-608)
    else
      if s<712 then
        if s<661 then
          if s<635 then
            if s<622 then
              if s<616 then
                if s<613 then
                  68280+158*(s-610)
                else
                  68755+159*(s-613)
              else
                if s<619 then
                  69232+160*(s-616)
                else
                  if s<620 then
                    69712
                  else
                    69872+161*(s-620)
            else
              if s<628 then
                if s<625 then
                  70194+161*(s-622)
                else
                  70678+162*(s-625)
              else
                if s<631 then
                  71164+163*(s-628)
                else
                  if s<633 then
                    71653+163*(s-631)
                  else
                    71980+164*(s-633)
          else
            if s<648 then
              if s<641 then
                if s<638 then
                  if s<636 then
                    72308
                  else
                    72472+165*(s-636)
                else
                  72802+165*(s-638)
              else
                if s<644 then
                  73298+166*(s-641)
                else
                  73796+167*(s-644)
            else
              if s<654 then
                if s<651 then
                  74464+168*(s-648)
                else
                  if s<652 then
                    74968
                  else
                    75136+169*(s-652)
              else
                if s<657 then
                  75474+169*(s-654)
                else
                  75982+170*(s-657)
        else
          if s<686 then
            if s<673 then
              if s<667 then
                if s<664 then
                  76663+171*(s-661)
                else
                  77176+172*(s-664)
              else
                if s<670 then
                  if s<668 then
                    77692
                  else
                    77864+173*(s-668)
                else
                  78210+173*(s-670)
            else
              if s<679 then
                if s<676 then
                  78730+174*(s-673)
                else
                  79252+175*(s-676)
              else
                if s<682 then
                  if s<680 then
                    79777
                  else
                    79952+176*(s-680)
                else
                  if s<684 then
                    80304+176*(s-682)
                  else
                    80656+177*(s-684)
          else
            if s<699 then
              if s<692 then
                if s<689 then
                  81010+177*(s-686)
                else
                  81542+178*(s-689)
              else
                if s<695 then
                  82076+179*(s-692)
                else
                  if s<697 then
                    82613+179*(s-695)
                  else
                    82972+180*(s-697)
            else
              if s<705 then
                if s<702 then
                  if s<700 then
                    83332
                  else
                    83512+181*(s-700)
                else
                  83874+181*(s-702)
              else
                if s<708 then
                  84418+182*(s-705)
                else
                  if s<710 then
                    84964+183*(s-708)
                  else
                    85330+201*(s-710)
      else
        if s<763 then
          if s<737 then
            if s<724 then
              if s<718 then
                if s<715 then
                  if s<713 then
                    85733
                  else
                    85935+203*(s-713)
                else
                  86341+203*(s-715)
              else
                86950+204*(s-718)
            else
              if s<730 then
                if s<727 then
                  88175+205*(s-724)
                else
                  if s<728 then
                    88791
                  else
                    88996+206*(s-728)
              else
                if s<733 then
                  89409+206*(s-730)
                else
                  if s<735 then
                    90028+207*(s-733)
                  else
                    90443+207*(s-735)
          else
            if s<750 then
              if s<743 then
                if s<740 then
                  90858+208*(s-737)
                else
                  91482+209*(s-740)
              else
                if s<746 then
                  if s<744 then
                    92109
                  else
                    92318+210*(s-744)
                else
                  if s<748 then
                    92738+210*(s-746)
                  else
                    93158+211*(s-748)
            else
              if s<756 then
                if s<753 then
                  93579+211*(s-750)
                else
                  if s<754 then
                    94213
                  else
                    94425+211*(s-754)
              else
                if s<759 then
                  if s<757 then
                    94848
                  else
                    95061+212*(s-757)
                else
                  if s<761 then
                    95486+213*(s-759)
                  else
                    95912+214*(s-761)
        else
          if s<788 then
            if s<775 then
              if s<769 then
                if s<766 then
                  96340+214*(s-763)
                else
                  96982+215*(s-766)
              else
                if s<772 then
                  if s<770 then
                    97627
                  else
                    97842+216*(s-770)
                else
                  if s<773 then
                    98273
                  else
                    98489+217*(s-773)
            else
              if s<781 then
                if s<778 then
                  98922+217*(s-775)
                else
                  if s<779 then
                    99573
                  else
                    99790+218*(s-779)
              else
                if s<784 then
                  100226+218*(s-781)
                else
                  100880+219*(s-784)
          else
            if s<801 then
              if s<794 then
                if s<791 then
                  if s<789 then
                    101757
                  else
                    101976+220*(s-789)
                else
                  102417+220*(s-791)
              else
                if s<797 then
                  if s<795 then
                    103078
                  else
                    103299+222*(s-795)
                else
                  103742+222*(s-797)
            else
              if s<807 then
                if s<804 then
                  104630+223*(s-801)
                else
                  if s<805 then
                    105299
                  else
                    105522+224*(s-805)
              else
                if s<810 then
                  105970+224*(s-807)
                else
                  if s<812 then
                    106643+224*(s-810)
                  else
                    107092+225*(s-812)

private theorem slice_0 :
    FiniteBooleanRows.slice 814 32 (row 102 values) 0=true := by decide +kernel

private theorem slice_1 :
    FiniteBooleanRows.slice 814 32 (row 102 values) 1=true := by decide +kernel

private theorem slice_2 :
    FiniteBooleanRows.slice 814 32 (row 102 values) 2=true := by decide +kernel

private theorem slice_3 :
    FiniteBooleanRows.slice 814 32 (row 102 values) 3=true := by decide +kernel

private theorem slice_4 :
    FiniteBooleanRows.slice 814 32 (row 102 values) 4=true := by decide +kernel

private theorem slice_5 :
    FiniteBooleanRows.slice 814 32 (row 102 values) 5=true := by decide +kernel

private theorem slice_6 :
    FiniteBooleanRows.slice 814 32 (row 102 values) 6=true := by decide +kernel

private theorem slice_7 :
    FiniteBooleanRows.slice 814 32 (row 102 values) 7=true := by decide +kernel

private theorem slice_8 :
    FiniteBooleanRows.slice 814 32 (row 102 values) 8=true := by decide +kernel

private theorem slice_9 :
    FiniteBooleanRows.slice 814 32 (row 102 values) 9=true := by decide +kernel

private theorem slice_10 :
    FiniteBooleanRows.slice 814 32 (row 102 values) 10=true := by decide +kernel

private theorem slice_11 :
    FiniteBooleanRows.slice 814 32 (row 102 values) 11=true := by decide +kernel

private theorem slice_12 :
    FiniteBooleanRows.slice 814 32 (row 102 values) 12=true := by decide +kernel

private theorem slice_13 :
    FiniteBooleanRows.slice 814 32 (row 102 values) 13=true := by decide +kernel

private theorem slice_14 :
    FiniteBooleanRows.slice 814 32 (row 102 values) 14=true := by decide +kernel

private theorem slice_15 :
    FiniteBooleanRows.slice 814 32 (row 102 values) 15=true := by decide +kernel

private theorem slice_16 :
    FiniteBooleanRows.slice 814 32 (row 102 values) 16=true := by decide +kernel

private theorem slice_17 :
    FiniteBooleanRows.slice 814 32 (row 102 values) 17=true := by decide +kernel

private theorem slice_18 :
    FiniteBooleanRows.slice 814 32 (row 102 values) 18=true := by decide +kernel

private theorem slice_19 :
    FiniteBooleanRows.slice 814 32 (row 102 values) 19=true := by decide +kernel

private theorem slice_20 :
    FiniteBooleanRows.slice 814 32 (row 102 values) 20=true := by decide +kernel

private theorem slice_21 :
    FiniteBooleanRows.slice 814 32 (row 102 values) 21=true := by decide +kernel

private theorem slice_22 :
    FiniteBooleanRows.slice 814 32 (row 102 values) 22=true := by decide +kernel

private theorem slice_23 :
    FiniteBooleanRows.slice 814 32 (row 102 values) 23=true := by decide +kernel

private theorem slice_24 :
    FiniteBooleanRows.slice 814 32 (row 102 values) 24=true := by decide +kernel

private theorem slice_25 :
    FiniteBooleanRows.slice 814 32 (row 102 values) 25=true := by decide +kernel

private theorem rows : (List.range (order 102+1)).all (row 102 values)=true := by
  apply FiniteBooleanRows.of_slices (width := 32) (by decide)
  intro i within
  change i<26 at within
  have possible : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14
    ∨ i=15 ∨ i=16 ∨ i=17 ∨ i=18 ∨ i=19 ∨ i=20 ∨ i=21 ∨ i=22 ∨ i=23 ∨ i=24 ∨ i=25 := by omega
  rcases possible with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

theorem profile : Nonempty (Profile 102) :=
  profile_from_rows 102 values rows (by decide +kernel)

#print axioms profile

end Erdos556External.Even47ProfileData102
