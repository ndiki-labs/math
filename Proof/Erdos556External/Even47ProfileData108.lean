module
import all Erdos556External.Even47ProfileWitness
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini. Private profile certificate for the half-length 108. -/
namespace Erdos556External.Even47ProfileData108

open Erdos556External.Even47Numerics
open Erdos556External.Even47ProfileWitness
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def values (s : Nat) : Nat :=
  if s<431 then
    if s<215 then
      if s<107 then
        if s<53 then
          if s<26 then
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
              if s<19 then
                if s<16 then
                  if s<14 then
                    78
                  else
                    91+14*(s-14)
                else
                  if s<17 then
                    120
                  else
                    136+17*(s-17)
              else
                if s<22 then
                  if s<20 then
                    171
                  else
                    190+20*(s-20)
                else
                  if s<24 then
                    231+22*(s-22)
                  else
                    276+24*(s-24)
          else
            if s<39 then
              if s<32 then
                if s<29 then
                  if s<27 then
                    325
                  else
                    351+27*(s-27)
                else
                  if s<30 then
                    406
                  else
                    435+30*(s-30)
              else
                if s<35 then
                  if s<33 then
                    496
                  else
                    528+33*(s-33)
                else
                  if s<37 then
                    595+35*(s-35)
                  else
                    666+37*(s-37)
            else
              if s<46 then
                if s<42 then
                  if s<40 then
                    741
                  else
                    780+40*(s-40)
                else
                  if s<44 then
                    861+42*(s-42)
                  else
                    946+44*(s-44)
              else
                if s<49 then
                  if s<47 then
                    1035
                  else
                    1081+47*(s-47)
                else
                  if s<51 then
                    1176+49*(s-49)
                  else
                    1275+51*(s-51)
        else
          if s<80 then
            if s<66 then
              if s<59 then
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
                if s<62 then
                  if s<60 then
                    1711
                  else
                    1770+60*(s-60)
                else
                  if s<64 then
                    1891+62*(s-62)
                  else
                    2016+64*(s-64)
            else
              if s<73 then
                if s<69 then
                  if s<67 then
                    2145
                  else
                    2211+67*(s-67)
                else
                  if s<71 then
                    2346+69*(s-69)
                  else
                    2485+71*(s-71)
              else
                if s<76 then
                  if s<74 then
                    2628
                  else
                    2701+74*(s-74)
                else
                  if s<78 then
                    2850+76*(s-76)
                  else
                    3003+78*(s-78)
          else
            if s<93 then
              if s<86 then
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
                if s<89 then
                  if s<87 then
                    3655
                  else
                    3741+87*(s-87)
                else
                  if s<91 then
                    3916+89*(s-89)
                  else
                    4095+91*(s-91)
            else
              if s<100 then
                if s<96 then
                  if s<94 then
                    4278
                  else
                    4371+94*(s-94)
                else
                  if s<98 then
                    4560+96*(s-96)
                  else
                    4753+98*(s-98)
              else
                if s<103 then
                  if s<101 then
                    4950
                  else
                    5050+101*(s-101)
                else
                  if s<105 then
                    5253+103*(s-103)
                  else
                    5460+105*(s-105)
      else
        if s<161 then
          if s<134 then
            if s<120 then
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
                  if s<118 then
                    6670+116*(s-116)
                  else
                    6903+118*(s-118)
            else
              if s<127 then
                if s<123 then
                  if s<121 then
                    7140
                  else
                    7260+121*(s-121)
                else
                  if s<125 then
                    7503+123*(s-123)
                  else
                    7750+125*(s-125)
              else
                if s<130 then
                  if s<128 then
                    8001
                  else
                    8128+128*(s-128)
                else
                  if s<132 then
                    8385+130*(s-130)
                  else
                    8646+132*(s-132)
          else
            if s<147 then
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
              if s<154 then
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
          if s<188 then
            if s<174 then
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
              if s<181 then
                if s<177 then
                  if s<175 then
                    15051
                  else
                    15225+175*(s-175)
                else
                  if s<179 then
                    15576+177*(s-177)
                  else
                    15931+179*(s-179)
              else
                if s<184 then
                  if s<182 then
                    16290
                  else
                    16471+182*(s-182)
                else
                  if s<186 then
                    16836+184*(s-184)
                  else
                    17205+186*(s-186)
          else
            if s<201 then
              if s<194 then
                if s<191 then
                  if s<189 then
                    17578
                  else
                    17766+189*(s-189)
                else
                  if s<192 then
                    18145
                  else
                    18336+192*(s-192)
              else
                if s<197 then
                  if s<195 then
                    18721
                  else
                    18915+195*(s-195)
                else
                  if s<199 then
                    19306+197*(s-197)
                  else
                    19701+199*(s-199)
            else
              if s<208 then
                if s<204 then
                  if s<202 then
                    20100
                  else
                    20301+202*(s-202)
                else
                  if s<206 then
                    20706+204*(s-204)
                  else
                    21115+206*(s-206)
              else
                if s<211 then
                  if s<209 then
                    21528
                  else
                    21736+209*(s-209)
                else
                  if s<213 then
                    22155+211*(s-211)
                  else
                    22578+213*(s-213)
    else
      if s<323 then
        if s<269 then
          if s<242 then
            if s<228 then
              if s<221 then
                if s<218 then
                  if s<216 then
                    23005
                  else
                    23006+2*(s-216)
                else
                  if s<219 then
                    23011
                  else
                    23015+5*(s-219)
              else
                if s<224 then
                  if s<222 then
                    23026
                  else
                    23033+8*(s-222)
                else
                  if s<226 then
                    23050+10*(s-224)
                  else
                    23071+12*(s-226)
            else
              if s<235 then
                if s<231 then
                  if s<229 then
                    23096
                  else
                    23110+15*(s-229)
                else
                  if s<233 then
                    23141+17*(s-231)
                  else
                    23176+19*(s-233)
              else
                if s<238 then
                  if s<236 then
                    23215
                  else
                    23236+22*(s-236)
                else
                  if s<240 then
                    23281+24*(s-238)
                  else
                    23330+26*(s-240)
          else
            if s<255 then
              if s<248 then
                if s<245 then
                  if s<243 then
                    23383
                  else
                    23411+29*(s-243)
                else
                  if s<246 then
                    23470
                  else
                    23501+32*(s-246)
              else
                if s<251 then
                  if s<249 then
                    23566
                  else
                    23600+35*(s-249)
                else
                  if s<253 then
                    23671+37*(s-251)
                  else
                    23746+39*(s-253)
            else
              if s<262 then
                if s<258 then
                  if s<256 then
                    23825
                  else
                    23866+42*(s-256)
                else
                  if s<260 then
                    23951+44*(s-258)
                  else
                    24040+46*(s-260)
              else
                if s<265 then
                  if s<263 then
                    24133
                  else
                    24181+49*(s-263)
                else
                  if s<267 then
                    24280+51*(s-265)
                  else
                    24383+53*(s-267)
        else
          if s<296 then
            if s<282 then
              if s<275 then
                if s<272 then
                  if s<270 then
                    24490
                  else
                    24545+56*(s-270)
                else
                  if s<273 then
                    24658
                  else
                    24716+59*(s-273)
              else
                if s<278 then
                  if s<276 then
                    24835
                  else
                    24896+62*(s-276)
                else
                  if s<280 then
                    25021+64*(s-278)
                  else
                    25150+66*(s-280)
            else
              if s<289 then
                if s<285 then
                  if s<283 then
                    25283
                  else
                    25351+69*(s-283)
                else
                  if s<287 then
                    25490+71*(s-285)
                  else
                    25633+73*(s-287)
              else
                if s<292 then
                  if s<290 then
                    25780
                  else
                    25855+76*(s-290)
                else
                  if s<294 then
                    26008+78*(s-292)
                  else
                    26165+80*(s-294)
          else
            if s<309 then
              if s<302 then
                if s<299 then
                  if s<297 then
                    26326
                  else
                    26408+83*(s-297)
                else
                  if s<300 then
                    26575
                  else
                    26660+86*(s-300)
              else
                if s<305 then
                  if s<303 then
                    26833
                  else
                    26921+89*(s-303)
                else
                  if s<307 then
                    27100+91*(s-305)
                  else
                    27283+93*(s-307)
            else
              if s<316 then
                if s<312 then
                  if s<310 then
                    27470
                  else
                    27565+96*(s-310)
                else
                  if s<314 then
                    27758+98*(s-312)
                  else
                    27955+100*(s-314)
              else
                if s<319 then
                  if s<317 then
                    28156
                  else
                    28258+103*(s-317)
                else
                  if s<321 then
                    28465+105*(s-319)
                  else
                    28676+107*(s-321)
      else
        if s<377 then
          if s<350 then
            if s<336 then
              if s<329 then
                if s<326 then
                  if s<324 then
                    28891
                  else
                    29000+110*(s-324)
                else
                  if s<327 then
                    29221
                  else
                    29333+113*(s-327)
              else
                if s<332 then
                  if s<330 then
                    29560
                  else
                    29675+116*(s-330)
                else
                  if s<334 then
                    29908+118*(s-332)
                  else
                    30145+120*(s-334)
            else
              if s<343 then
                if s<339 then
                  if s<337 then
                    30386
                  else
                    30508+123*(s-337)
                else
                  if s<341 then
                    30755+125*(s-339)
                  else
                    31006+127*(s-341)
              else
                if s<346 then
                  if s<344 then
                    31261
                  else
                    31390+130*(s-344)
                else
                  if s<348 then
                    31651+132*(s-346)
                  else
                    31916+134*(s-348)
          else
            if s<363 then
              if s<356 then
                if s<353 then
                  if s<351 then
                    32185
                  else
                    32321+137*(s-351)
                else
                  if s<354 then
                    32596
                  else
                    32735+140*(s-354)
              else
                if s<359 then
                  if s<357 then
                    33016
                  else
                    33158+143*(s-357)
                else
                  if s<361 then
                    33445+145*(s-359)
                  else
                    33736+147*(s-361)
            else
              if s<370 then
                if s<366 then
                  if s<364 then
                    34031
                  else
                    34180+150*(s-364)
                else
                  if s<368 then
                    34481+152*(s-366)
                  else
                    34786+154*(s-368)
              else
                if s<373 then
                  if s<371 then
                    35095
                  else
                    35251+157*(s-371)
                else
                  if s<375 then
                    35566+159*(s-373)
                  else
                    35885+161*(s-375)
        else
          if s<404 then
            if s<390 then
              if s<383 then
                if s<380 then
                  if s<378 then
                    36208
                  else
                    36371+164*(s-378)
                else
                  if s<381 then
                    36700
                  else
                    36866+167*(s-381)
              else
                if s<386 then
                  if s<384 then
                    37201
                  else
                    37370+170*(s-384)
                else
                  if s<388 then
                    37711+172*(s-386)
                  else
                    38056+174*(s-388)
            else
              if s<397 then
                if s<393 then
                  if s<391 then
                    38405
                  else
                    38581+177*(s-391)
                else
                  if s<395 then
                    38936+179*(s-393)
                  else
                    39295+181*(s-395)
              else
                if s<400 then
                  if s<398 then
                    39658
                  else
                    39841+184*(s-398)
                else
                  if s<402 then
                    40210+186*(s-400)
                  else
                    40583+188*(s-402)
          else
            if s<417 then
              if s<410 then
                if s<407 then
                  if s<405 then
                    40960
                  else
                    41150+191*(s-405)
                else
                  if s<408 then
                    41533
                  else
                    41726+194*(s-408)
              else
                if s<413 then
                  if s<411 then
                    42115
                  else
                    42311+197*(s-411)
                else
                  if s<415 then
                    42706+199*(s-413)
                  else
                    43105+201*(s-415)
            else
              if s<424 then
                if s<420 then
                  if s<418 then
                    43508
                  else
                    43711+204*(s-418)
                else
                  if s<422 then
                    44120+206*(s-420)
                  else
                    44533+208*(s-422)
              else
                if s<427 then
                  if s<425 then
                    44950
                  else
                    45160+211*(s-425)
                else
                  if s<429 then
                    45583+213*(s-427)
                  else
                    46010+215*(s-429)
  else
    if s<646 then
      if s<538 then
        if s<484 then
          if s<457 then
            if s<444 then
              if s<437 then
                if s<434 then
                  if s<432 then
                    46361
                  else
                    46474+114*(s-432)
                else
                  46702+114*(s-434)
              else
                if s<440 then
                  47045+115*(s-437)
                else
                  47390+116*(s-440)
            else
              if s<450 then
                if s<447 then
                  47854+117*(s-444)
                else
                  if s<448 then
                    48205
                  else
                    48322+118*(s-448)
              else
                if s<453 then
                  48558+118*(s-450)
                else
                  48913+119*(s-453)
          else
            if s<470 then
              if s<463 then
                if s<460 then
                  49390+120*(s-457)
                else
                  49750+121*(s-460)
              else
                if s<466 then
                  if s<464 then
                    50113
                  else
                    50234+122*(s-464)
                else
                  if s<468 then
                    50478+122*(s-466)
                  else
                    50722+123*(s-468)
            else
              if s<477 then
                if s<473 then
                  50968+123*(s-470)
                else
                  51338+124*(s-473)
              else
                if s<480 then
                  51835+125*(s-477)
                else
                  52210+126*(s-480)
        else
          if s<511 then
            if s<497 then
              if s<490 then
                if s<487 then
                  52714+127*(s-484)
                else
                  if s<488 then
                    53095
                  else
                    53222+128*(s-488)
              else
                if s<493 then
                  53478+128*(s-490)
                else
                  53863+129*(s-493)
            else
              if s<504 then
                if s<500 then
                  54380+130*(s-497)
                else
                  54770+131*(s-500)
              else
                if s<507 then
                  55294+132*(s-504)
                else
                  if s<509 then
                    55690+132*(s-507)
                  else
                    55955+133*(s-509)
          else
            if s<524 then
              if s<517 then
                if s<514 then
                  if s<512 then
                    56221
                  else
                    56354+134*(s-512)
                else
                  56622+134*(s-514)
              else
                if s<520 then
                  57025+135*(s-517)
                else
                  57430+136*(s-520)
            else
              if s<531 then
                if s<527 then
                  57974+137*(s-524)
                else
                  if s<529 then
                    58385+137*(s-527)
                  else
                    58660+138*(s-529)
              else
                if s<534 then
                  if s<532 then
                    58936
                  else
                    59074+139*(s-532)
                else
                  if s<536 then
                    59352+139*(s-534)
                  else
                    59630+140*(s-536)
      else
        if s<592 then
          if s<565 then
            if s<551 then
              if s<544 then
                if s<541 then
                  59910+140*(s-538)
                else
                  60331+141*(s-541)
              else
                if s<547 then
                  60754+142*(s-544)
                else
                  if s<549 then
                    61180+142*(s-547)
                  else
                    61465+143*(s-549)
            else
              if s<558 then
                if s<554 then
                  if s<552 then
                    61751
                  else
                    61894+144*(s-552)
                else
                  if s<556 then
                    62182+144*(s-554)
                  else
                    62470+145*(s-556)
              else
                if s<561 then
                  62760+145*(s-558)
                else
                  63196+146*(s-561)
          else
            if s<578 then
              if s<571 then
                if s<568 then
                  63781+147*(s-565)
                else
                  64222+148*(s-568)
              else
                if s<574 then
                  if s<572 then
                    64666
                  else
                    64814+149*(s-572)
                else
                  if s<576 then
                    65112+149*(s-574)
                  else
                    65410+150*(s-576)
            else
              if s<585 then
                if s<581 then
                  65710+150*(s-578)
                else
                  66161+151*(s-581)
              else
                if s<588 then
                  66766+152*(s-585)
                else
                  67222+153*(s-588)
        else
          if s<619 then
            if s<605 then
              if s<598 then
                if s<595 then
                  67834+154*(s-592)
                else
                  if s<596 then
                    68296
                  else
                    68450+155*(s-596)
              else
                if s<601 then
                  68760+155*(s-598)
                else
                  69226+156*(s-601)
            else
              if s<612 then
                if s<608 then
                  69851+157*(s-605)
                else
                  70322+158*(s-608)
              else
                if s<615 then
                  70954+159*(s-612)
                else
                  if s<617 then
                    71431+159*(s-615)
                  else
                    71750+160*(s-617)
          else
            if s<632 then
              if s<625 then
                if s<622 then
                  if s<620 then
                    72070
                  else
                    72230+161*(s-620)
                else
                  72552+161*(s-622)
              else
                if s<628 then
                  73036+162*(s-625)
                else
                  73522+163*(s-628)
            else
              if s<639 then
                if s<635 then
                  74174+164*(s-632)
                else
                  if s<637 then
                    74666+164*(s-635)
                  else
                    74995+165*(s-637)
              else
                if s<642 then
                  if s<640 then
                    75325
                  else
                    75490+166*(s-640)
                else
                  if s<644 then
                    75822+166*(s-642)
                  else
                    76154+167*(s-644)
    else
      if s<754 then
        if s<700 then
          if s<673 then
            if s<659 then
              if s<652 then
                if s<649 then
                  76488+167*(s-646)
                else
                  76990+168*(s-649)
              else
                if s<655 then
                  77494+169*(s-652)
                else
                  if s<657 then
                    78001+169*(s-655)
                  else
                    78340+170*(s-657)
            else
              if s<666 then
                if s<662 then
                  if s<660 then
                    78680
                  else
                    78850+171*(s-660)
                else
                  if s<664 then
                    79192+171*(s-662)
                  else
                    79534+172*(s-664)
              else
                if s<669 then
                  79878+172*(s-666)
                else
                  80395+173*(s-669)
          else
            if s<686 then
              if s<679 then
                if s<676 then
                  81088+174*(s-673)
                else
                  81610+175*(s-676)
              else
                if s<682 then
                  if s<680 then
                    82135
                  else
                    82310+176*(s-680)
                else
                  if s<684 then
                    82662+176*(s-682)
                  else
                    83014+177*(s-684)
            else
              if s<693 then
                if s<689 then
                  83368+177*(s-686)
                else
                  83900+178*(s-689)
              else
                if s<696 then
                  84613+179*(s-693)
                else
                  85150+180*(s-696)
        else
          if s<727 then
            if s<713 then
              if s<706 then
                if s<703 then
                  85870+181*(s-700)
                else
                  if s<704 then
                    86413
                  else
                    86594+182*(s-704)
              else
                if s<709 then
                  86958+182*(s-706)
                else
                  87505+183*(s-709)
            else
              if s<720 then
                if s<716 then
                  88238+184*(s-713)
                else
                  88790+185*(s-716)
              else
                if s<723 then
                  89530+186*(s-720)
                else
                  if s<725 then
                    90088+186*(s-723)
                  else
                    90461+187*(s-725)
          else
            if s<740 then
              if s<733 then
                if s<730 then
                  if s<728 then
                    90835
                  else
                    91022+188*(s-728)
                else
                  91398+188*(s-730)
              else
                if s<736 then
                  91963+189*(s-733)
                else
                  92530+190*(s-736)
            else
              if s<747 then
                if s<743 then
                  93290+191*(s-740)
                else
                  if s<745 then
                    93863+191*(s-743)
                  else
                    94246+204*(s-745)
              else
                if s<750 then
                  if s<748 then
                    94662
                  else
                    94875+212*(s-748)
                else
                  if s<752 then
                    95300+214*(s-750)
                  else
                    95727+214*(s-752)
      else
        if s<808 then
          if s<781 then
            if s<767 then
              if s<760 then
                if s<757 then
                  96155+214*(s-754)
                else
                  96798+215*(s-757)
              else
                if s<763 then
                  if s<761 then
                    97443
                  else
                    97658+216*(s-761)
                else
                  if s<765 then
                    98090+216*(s-763)
                  else
                    98523+216*(s-765)
            else
              if s<774 then
                if s<770 then
                  if s<768 then
                    98956
                  else
                    99173+218*(s-768)
                else
                  if s<772 then
                    99608+218*(s-770)
                  else
                    100044+219*(s-772)
              else
                if s<777 then
                  100481+219*(s-774)
                else
                  if s<779 then
                    101138+219*(s-777)
                  else
                    101577+220*(s-779)
          else
            if s<794 then
              if s<787 then
                if s<784 then
                  if s<782 then
                    102017
                  else
                    102237+221*(s-782)
                else
                  102679+221*(s-784)
              else
                if s<790 then
                  103342+222*(s-787)
                else
                  if s<792 then
                    104008+223*(s-790)
                  else
                    104453+223*(s-792)
            else
              if s<801 then
                if s<797 then
                  if s<795 then
                    104899
                  else
                    105123+223*(s-795)
                else
                  if s<799 then
                    105570+224*(s-797)
                  else
                    106018+225*(s-799)
              else
                if s<804 then
                  106467+225*(s-801)
                else
                  if s<806 then
                    107143+225*(s-804)
                  else
                    107594+226*(s-806)
        else
          if s<835 then
            if s<821 then
              if s<814 then
                if s<811 then
                  if s<809 then
                    108047
                  else
                    108273+227*(s-809)
                else
                  if s<812 then
                    108727
                  else
                    108954+228*(s-812)
              else
                if s<817 then
                  109409+228*(s-814)
                else
                  if s<819 then
                    110094+228*(s-817)
                  else
                    110551+229*(s-819)
            else
              if s<828 then
                if s<824 then
                  111009+230*(s-821)
                else
                  if s<826 then
                    111699+230*(s-824)
                  else
                    112159+231*(s-826)
              else
                if s<831 then
                  112621+231*(s-828)
                else
                  113315+232*(s-831)
          else
            if s<848 then
              if s<841 then
                if s<838 then
                  if s<836 then
                    114244
                  else
                    114476+233*(s-836)
                else
                  114942+234*(s-838)
              else
                if s<844 then
                  if s<842 then
                    115643
                  else
                    115878+234*(s-842)
                else
                  116346+235*(s-844)
            else
              if s<855 then
                if s<851 then
                  117287+236*(s-848)
                else
                  if s<853 then
                    117995+236*(s-851)
                  else
                    118468+237*(s-853)
              else
                if s<858 then
                  if s<856 then
                    118942
                  else
                    119179+238*(s-856)
                else
                  if s<860 then
                    119654+238*(s-858)
                  else
                    120131+238*(s-860)

private theorem slice_0 :
    FiniteBooleanRows.slice 862 32 (row 108 values) 0=true := by decide +kernel

private theorem slice_1 :
    FiniteBooleanRows.slice 862 32 (row 108 values) 1=true := by decide +kernel

private theorem slice_2 :
    FiniteBooleanRows.slice 862 32 (row 108 values) 2=true := by decide +kernel

private theorem slice_3 :
    FiniteBooleanRows.slice 862 32 (row 108 values) 3=true := by decide +kernel

private theorem slice_4 :
    FiniteBooleanRows.slice 862 32 (row 108 values) 4=true := by decide +kernel

private theorem slice_5 :
    FiniteBooleanRows.slice 862 32 (row 108 values) 5=true := by decide +kernel

private theorem slice_6 :
    FiniteBooleanRows.slice 862 32 (row 108 values) 6=true := by decide +kernel

private theorem slice_7 :
    FiniteBooleanRows.slice 862 32 (row 108 values) 7=true := by decide +kernel

private theorem slice_8 :
    FiniteBooleanRows.slice 862 32 (row 108 values) 8=true := by decide +kernel

private theorem slice_9 :
    FiniteBooleanRows.slice 862 32 (row 108 values) 9=true := by decide +kernel

private theorem slice_10 :
    FiniteBooleanRows.slice 862 32 (row 108 values) 10=true := by decide +kernel

private theorem slice_11 :
    FiniteBooleanRows.slice 862 32 (row 108 values) 11=true := by decide +kernel

private theorem slice_12 :
    FiniteBooleanRows.slice 862 32 (row 108 values) 12=true := by decide +kernel

private theorem slice_13 :
    FiniteBooleanRows.slice 862 32 (row 108 values) 13=true := by decide +kernel

private theorem slice_14 :
    FiniteBooleanRows.slice 862 32 (row 108 values) 14=true := by decide +kernel

private theorem slice_15 :
    FiniteBooleanRows.slice 862 32 (row 108 values) 15=true := by decide +kernel

private theorem slice_16 :
    FiniteBooleanRows.slice 862 32 (row 108 values) 16=true := by decide +kernel

private theorem slice_17 :
    FiniteBooleanRows.slice 862 32 (row 108 values) 17=true := by decide +kernel

private theorem slice_18 :
    FiniteBooleanRows.slice 862 32 (row 108 values) 18=true := by decide +kernel

private theorem slice_19 :
    FiniteBooleanRows.slice 862 32 (row 108 values) 19=true := by decide +kernel

private theorem slice_20 :
    FiniteBooleanRows.slice 862 32 (row 108 values) 20=true := by decide +kernel

private theorem slice_21 :
    FiniteBooleanRows.slice 862 32 (row 108 values) 21=true := by decide +kernel

private theorem slice_22 :
    FiniteBooleanRows.slice 862 32 (row 108 values) 22=true := by decide +kernel

private theorem slice_23 :
    FiniteBooleanRows.slice 862 32 (row 108 values) 23=true := by decide +kernel

private theorem slice_24 :
    FiniteBooleanRows.slice 862 32 (row 108 values) 24=true := by decide +kernel

private theorem slice_25 :
    FiniteBooleanRows.slice 862 32 (row 108 values) 25=true := by decide +kernel

private theorem slice_26 :
    FiniteBooleanRows.slice 862 32 (row 108 values) 26=true := by decide +kernel

private theorem rows : (List.range (order 108+1)).all (row 108 values)=true := by
  apply FiniteBooleanRows.of_slices (width := 32) (by decide)
  intro i within
  change i<27 at within
  have possible : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14
    ∨ i=15 ∨ i=16 ∨ i=17 ∨ i=18 ∨ i=19 ∨ i=20 ∨ i=21 ∨ i=22 ∨ i=23 ∨ i=24 ∨ i=25 ∨ i=26 := by omega
  rcases possible with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

theorem profile : Nonempty (Profile 108) :=
  profile_from_rows 108 values rows (by decide +kernel)

#print axioms profile

end Erdos556External.Even47ProfileData108
