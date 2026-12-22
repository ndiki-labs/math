module
import all Erdos556External.Even47ProfileWitness
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini. Private profile certificate for the half-length 106. -/
namespace Erdos556External.Even47ProfileData106

open Erdos556External.Even47Numerics
open Erdos556External.Even47ProfileWitness
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def values (s : Nat) : Nat :=
  if s<423 then
    if s<211 then
      if s<105 then
        if s<52 then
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
              if s<45 then
                if s<42 then
                  if s<40 then
                    741
                  else
                    780+40*(s-40)
                else
                  if s<43 then
                    861
                  else
                    903+43*(s-43)
              else
                if s<48 then
                  if s<46 then
                    990
                  else
                    1035+46*(s-46)
                else
                  if s<50 then
                    1128+48*(s-48)
                  else
                    1225+50*(s-50)
        else
          if s<78 then
            if s<65 then
              if s<58 then
                if s<55 then
                  if s<53 then
                    1326
                  else
                    1378+53*(s-53)
                else
                  if s<56 then
                    1485
                  else
                    1540+56*(s-56)
              else
                if s<61 then
                  if s<59 then
                    1653
                  else
                    1711+59*(s-59)
                else
                  if s<63 then
                    1830+61*(s-61)
                  else
                    1953+63*(s-63)
            else
              if s<71 then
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
                if s<74 then
                  if s<72 then
                    2485
                  else
                    2556+72*(s-72)
                else
                  if s<76 then
                    2701+74*(s-74)
                  else
                    2850+76*(s-76)
          else
            if s<91 then
              if s<84 then
                if s<81 then
                  if s<79 then
                    3003
                  else
                    3081+79*(s-79)
                else
                  if s<82 then
                    3240
                  else
                    3321+82*(s-82)
              else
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
              if s<98 then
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
        if s<158 then
          if s<131 then
            if s<118 then
              if s<111 then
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
                if s<114 then
                  if s<112 then
                    6105
                  else
                    6216+112*(s-112)
                else
                  if s<116 then
                    6441+114*(s-114)
                  else
                    6670+116*(s-116)
            else
              if s<124 then
                if s<121 then
                  if s<119 then
                    6903
                  else
                    7021+119*(s-119)
                else
                  if s<122 then
                    7260
                  else
                    7381+122*(s-122)
              else
                if s<127 then
                  if s<125 then
                    7626
                  else
                    7750+125*(s-125)
                else
                  if s<129 then
                    8001+127*(s-127)
                  else
                    8256+129*(s-129)
          else
            if s<144 then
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
                  if s<142 then
                    9730+140*(s-140)
                  else
                    10011+142*(s-142)
            else
              if s<151 then
                if s<147 then
                  if s<145 then
                    10296
                  else
                    10440+145*(s-145)
                else
                  if s<149 then
                    10731+147*(s-147)
                  else
                    11026+149*(s-149)
              else
                if s<154 then
                  if s<152 then
                    11325
                  else
                    11476+152*(s-152)
                else
                  if s<156 then
                    11781+154*(s-154)
                  else
                    12090+156*(s-156)
        else
          if s<184 then
            if s<171 then
              if s<164 then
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
                if s<167 then
                  if s<165 then
                    13366
                  else
                    13530+165*(s-165)
                else
                  if s<169 then
                    13861+167*(s-167)
                  else
                    14196+169*(s-169)
            else
              if s<177 then
                if s<174 then
                  if s<172 then
                    14535
                  else
                    14706+172*(s-172)
                else
                  if s<175 then
                    15051
                  else
                    15225+175*(s-175)
              else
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
            if s<197 then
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
              if s<204 then
                if s<200 then
                  if s<198 then
                    19306
                  else
                    19503+198*(s-198)
                else
                  if s<202 then
                    19900+200*(s-200)
                  else
                    20301+202*(s-202)
              else
                if s<207 then
                  if s<205 then
                    20706
                  else
                    20910+205*(s-205)
                else
                  if s<209 then
                    21321+207*(s-207)
                  else
                    21736+209*(s-209)
    else
      if s<317 then
        if s<264 then
          if s<237 then
            if s<224 then
              if s<217 then
                if s<214 then
                  if s<212 then
                    22155
                  else
                    22156+2*(s-212)
                else
                  if s<215 then
                    22161
                  else
                    22165+5*(s-215)
              else
                if s<220 then
                  if s<218 then
                    22176
                  else
                    22183+8*(s-218)
                else
                  if s<222 then
                    22200+10*(s-220)
                  else
                    22221+12*(s-222)
            else
              if s<230 then
                if s<227 then
                  if s<225 then
                    22246
                  else
                    22260+15*(s-225)
                else
                  if s<228 then
                    22291
                  else
                    22308+18*(s-228)
              else
                if s<233 then
                  if s<231 then
                    22345
                  else
                    22365+21*(s-231)
                else
                  if s<235 then
                    22408+23*(s-233)
                  else
                    22455+25*(s-235)
          else
            if s<250 then
              if s<243 then
                if s<240 then
                  if s<238 then
                    22506
                  else
                    22533+28*(s-238)
                else
                  if s<241 then
                    22590
                  else
                    22620+31*(s-241)
              else
                if s<246 then
                  if s<244 then
                    22683
                  else
                    22716+34*(s-244)
                else
                  if s<248 then
                    22785+36*(s-246)
                  else
                    22858+38*(s-248)
            else
              if s<257 then
                if s<253 then
                  if s<251 then
                    22935
                  else
                    22975+41*(s-251)
                else
                  if s<255 then
                    23058+43*(s-253)
                  else
                    23145+45*(s-255)
              else
                if s<260 then
                  if s<258 then
                    23236
                  else
                    23283+48*(s-258)
                else
                  if s<262 then
                    23380+50*(s-260)
                  else
                    23481+52*(s-262)
        else
          if s<290 then
            if s<277 then
              if s<270 then
                if s<267 then
                  if s<265 then
                    23586
                  else
                    23640+55*(s-265)
                else
                  if s<268 then
                    23751
                  else
                    23808+58*(s-268)
              else
                if s<273 then
                  if s<271 then
                    23925
                  else
                    23985+61*(s-271)
                else
                  if s<275 then
                    24108+63*(s-273)
                  else
                    24235+65*(s-275)
            else
              if s<283 then
                if s<280 then
                  if s<278 then
                    24366
                  else
                    24433+68*(s-278)
                else
                  if s<281 then
                    24570
                  else
                    24640+71*(s-281)
              else
                if s<286 then
                  if s<284 then
                    24783
                  else
                    24856+74*(s-284)
                else
                  if s<288 then
                    25005+76*(s-286)
                  else
                    25158+78*(s-288)
          else
            if s<303 then
              if s<296 then
                if s<293 then
                  if s<291 then
                    25315
                  else
                    25395+81*(s-291)
                else
                  if s<294 then
                    25558
                  else
                    25641+84*(s-294)
              else
                if s<299 then
                  if s<297 then
                    25810
                  else
                    25896+87*(s-297)
                else
                  if s<301 then
                    26071+89*(s-299)
                  else
                    26250+91*(s-301)
            else
              if s<310 then
                if s<306 then
                  if s<304 then
                    26433
                  else
                    26526+94*(s-304)
                else
                  if s<308 then
                    26715+96*(s-306)
                  else
                    26908+98*(s-308)
              else
                if s<313 then
                  if s<311 then
                    27105
                  else
                    27205+101*(s-311)
                else
                  if s<315 then
                    27408+103*(s-313)
                  else
                    27615+105*(s-315)
      else
        if s<370 then
          if s<343 then
            if s<330 then
              if s<323 then
                if s<320 then
                  if s<318 then
                    27826
                  else
                    27933+108*(s-318)
                else
                  if s<321 then
                    28150
                  else
                    28260+111*(s-321)
              else
                if s<326 then
                  if s<324 then
                    28483
                  else
                    28596+114*(s-324)
                else
                  if s<328 then
                    28825+116*(s-326)
                  else
                    29058+118*(s-328)
            else
              if s<336 then
                if s<333 then
                  if s<331 then
                    29295
                  else
                    29415+121*(s-331)
                else
                  if s<334 then
                    29658
                  else
                    29781+124*(s-334)
              else
                if s<339 then
                  if s<337 then
                    30030
                  else
                    30156+127*(s-337)
                else
                  if s<341 then
                    30411+129*(s-339)
                  else
                    30670+131*(s-341)
          else
            if s<356 then
              if s<349 then
                if s<346 then
                  if s<344 then
                    30933
                  else
                    31066+134*(s-344)
                else
                  if s<347 then
                    31335
                  else
                    31471+137*(s-347)
              else
                if s<352 then
                  if s<350 then
                    31746
                  else
                    31885+140*(s-350)
                else
                  if s<354 then
                    32166+142*(s-352)
                  else
                    32451+144*(s-354)
            else
              if s<363 then
                if s<359 then
                  if s<357 then
                    32740
                  else
                    32886+147*(s-357)
                else
                  if s<361 then
                    33181+149*(s-359)
                  else
                    33480+151*(s-361)
              else
                if s<366 then
                  if s<364 then
                    33783
                  else
                    33936+154*(s-364)
                else
                  if s<368 then
                    34245+156*(s-366)
                  else
                    34558+158*(s-368)
        else
          if s<396 then
            if s<383 then
              if s<376 then
                if s<373 then
                  if s<371 then
                    34875
                  else
                    35035+161*(s-371)
                else
                  if s<374 then
                    35358
                  else
                    35521+164*(s-374)
              else
                if s<379 then
                  if s<377 then
                    35850
                  else
                    36016+167*(s-377)
                else
                  if s<381 then
                    36351+169*(s-379)
                  else
                    36690+171*(s-381)
            else
              if s<389 then
                if s<386 then
                  if s<384 then
                    37033
                  else
                    37206+174*(s-384)
                else
                  if s<387 then
                    37555
                  else
                    37731+177*(s-387)
              else
                if s<392 then
                  if s<390 then
                    38086
                  else
                    38265+180*(s-390)
                else
                  if s<394 then
                    38626+182*(s-392)
                  else
                    38991+184*(s-394)
          else
            if s<409 then
              if s<402 then
                if s<399 then
                  if s<397 then
                    39360
                  else
                    39546+187*(s-397)
                else
                  if s<400 then
                    39921
                  else
                    40110+190*(s-400)
              else
                if s<405 then
                  if s<403 then
                    40491
                  else
                    40683+193*(s-403)
                else
                  if s<407 then
                    41070+195*(s-405)
                  else
                    41461+197*(s-407)
            else
              if s<416 then
                if s<412 then
                  if s<410 then
                    41856
                  else
                    42055+200*(s-410)
                else
                  if s<414 then
                    42456+202*(s-412)
                  else
                    42861+204*(s-414)
              else
                if s<419 then
                  if s<417 then
                    43270
                  else
                    43476+207*(s-417)
                else
                  if s<421 then
                    43891+209*(s-419)
                  else
                    44310+211*(s-421)
  else
    if s<634 then
      if s<528 then
        if s<475 then
          if s<449 then
            if s<436 then
              if s<429 then
                if s<426 then
                  if s<424 then
                    44661
                  else
                    44772+112*(s-424)
                else
                  44996+112*(s-426)
              else
                if s<432 then
                  45333+113*(s-429)
                else
                  45672+114*(s-432)
            else
              if s<442 then
                if s<439 then
                  46128+115*(s-436)
                else
                  if s<440 then
                    46473
                  else
                    46588+116*(s-440)
              else
                if s<445 then
                  46820+116*(s-442)
                else
                  47169+117*(s-445)
          else
            if s<462 then
              if s<455 then
                if s<452 then
                  47638+118*(s-449)
                else
                  47992+119*(s-452)
              else
                if s<458 then
                  if s<456 then
                    48349
                  else
                    48468+120*(s-456)
                else
                  if s<460 then
                    48708+120*(s-458)
                  else
                    48948+121*(s-460)
            else
              if s<468 then
                if s<465 then
                  49190+121*(s-462)
                else
                  49554+122*(s-465)
              else
                if s<471 then
                  49920+123*(s-468)
                else
                  if s<473 then
                    50289+123*(s-471)
                  else
                    50536+124*(s-473)
        else
          if s<501 then
            if s<488 then
              if s<481 then
                if s<478 then
                  if s<476 then
                    50784
                  else
                    50908+125*(s-476)
                else
                  51158+125*(s-478)
              else
                if s<484 then
                  51534+126*(s-481)
                else
                  51912+127*(s-484)
            else
              if s<494 then
                if s<491 then
                  52420+128*(s-488)
                else
                  if s<492 then
                    52804
                  else
                    52932+129*(s-492)
              else
                if s<497 then
                  53190+129*(s-494)
                else
                  53578+130*(s-497)
          else
            if s<514 then
              if s<507 then
                if s<504 then
                  54099+131*(s-501)
                else
                  54492+132*(s-504)
              else
                if s<510 then
                  if s<508 then
                    54888
                  else
                    55020+133*(s-508)
                else
                  if s<512 then
                    55286+133*(s-510)
                  else
                    55552+134*(s-512)
            else
              if s<521 then
                if s<517 then
                  55820+134*(s-514)
                else
                  56223+135*(s-517)
              else
                if s<524 then
                  56764+136*(s-521)
                else
                  57172+137*(s-524)
      else
        if s<581 then
          if s<554 then
            if s<541 then
              if s<534 then
                if s<531 then
                  57720+138*(s-528)
                else
                  if s<532 then
                    58134
                  else
                    58272+139*(s-532)
              else
                if s<537 then
                  58550+139*(s-534)
                else
                  58968+140*(s-537)
            else
              if s<547 then
                if s<544 then
                  59529+141*(s-541)
                else
                  59952+142*(s-544)
              else
                if s<550 then
                  if s<548 then
                    60378
                  else
                    60520+143*(s-548)
                else
                  if s<552 then
                    60806+143*(s-550)
                  else
                    61092+144*(s-552)
          else
            if s<567 then
              if s<560 then
                if s<557 then
                  61380+144*(s-554)
                else
                  61813+145*(s-557)
              else
                if s<563 then
                  62248+146*(s-560)
                else
                  if s<565 then
                    62686+146*(s-563)
                  else
                    62979+147*(s-565)
            else
              if s<574 then
                if s<570 then
                  if s<568 then
                    63273
                  else
                    63420+148*(s-568)
                else
                  if s<572 then
                    63716+148*(s-570)
                  else
                    64012+149*(s-572)
              else
                if s<577 then
                  64310+149*(s-574)
                else
                  64758+150*(s-577)
        else
          if s<607 then
            if s<594 then
              if s<587 then
                if s<584 then
                  65359+151*(s-581)
                else
                  65812+152*(s-584)
              else
                if s<590 then
                  if s<588 then
                    66268
                  else
                    66420+153*(s-588)
                else
                  if s<592 then
                    66726+153*(s-590)
                  else
                    67032+154*(s-592)
            else
              if s<600 then
                if s<597 then
                  67340+154*(s-594)
                else
                  67803+155*(s-597)
              else
                if s<603 then
                  68268+156*(s-600)
                else
                  if s<605 then
                    68736+156*(s-603)
                  else
                    69049+157*(s-605)
          else
            if s<620 then
              if s<613 then
                if s<610 then
                  if s<608 then
                    69363
                  else
                    69520+158*(s-608)
                else
                  69836+158*(s-610)
              else
                if s<616 then
                  70311+159*(s-613)
                else
                  70788+160*(s-616)
            else
              if s<627 then
                if s<623 then
                  71428+161*(s-620)
                else
                  if s<625 then
                    71911+161*(s-623)
                  else
                    72234+162*(s-625)
              else
                if s<630 then
                  if s<628 then
                    72558
                  else
                    72720+163*(s-628)
                else
                  if s<632 then
                    73046+163*(s-630)
                  else
                    73372+164*(s-632)
    else
      if s<740 then
        if s<687 then
          if s<660 then
            if s<647 then
              if s<640 then
                if s<637 then
                  73700+164*(s-634)
                else
                  74193+165*(s-637)
              else
                if s<643 then
                  74688+166*(s-640)
                else
                  if s<645 then
                    75186+166*(s-643)
                  else
                    75519+167*(s-645)
            else
              if s<653 then
                if s<650 then
                  if s<648 then
                    75853
                  else
                    76020+168*(s-648)
                else
                  76356+168*(s-650)
              else
                if s<656 then
                  76861+169*(s-653)
                else
                  77368+170*(s-656)
          else
            if s<673 then
              if s<666 then
                if s<663 then
                  78048+171*(s-660)
                else
                  if s<664 then
                    78561
                  else
                    78732+172*(s-664)
              else
                if s<669 then
                  79076+172*(s-666)
                else
                  79593+173*(s-669)
            else
              if s<680 then
                if s<676 then
                  80286+174*(s-673)
                else
                  80808+175*(s-676)
              else
                if s<683 then
                  81508+176*(s-680)
                else
                  if s<685 then
                    82036+176*(s-683)
                  else
                    82389+177*(s-685)
        else
          if s<713 then
            if s<700 then
              if s<693 then
                if s<690 then
                  if s<688 then
                    82743
                  else
                    82920+178*(s-688)
                else
                  83276+178*(s-690)
              else
                if s<696 then
                  83811+179*(s-693)
                else
                  84348+180*(s-696)
            else
              if s<706 then
                if s<703 then
                  85068+181*(s-700)
                else
                  if s<704 then
                    85611
                  else
                    85792+182*(s-704)
              else
                if s<709 then
                  86156+182*(s-706)
                else
                  86703+183*(s-709)
          else
            if s<726 then
              if s<719 then
                if s<716 then
                  87436+184*(s-713)
                else
                  87988+185*(s-716)
              else
                if s<722 then
                  if s<720 then
                    88543
                  else
                    88728+186*(s-720)
                else
                  if s<724 then
                    89100+186*(s-722)
                  else
                    89472+187*(s-724)
            else
              if s<733 then
                if s<729 then
                  89846+187*(s-726)
                else
                  90408+188*(s-729)
              else
                if s<736 then
                  if s<734 then
                    91161
                  else
                    91358+209*(s-734)
                else
                  if s<738 then
                    91776+209*(s-736)
                  else
                    92195+209*(s-738)
      else
        if s<793 then
          if s<766 then
            if s<753 then
              if s<746 then
                if s<743 then
                  if s<741 then
                    92614
                  else
                    92825+210*(s-741)
                else
                  if s<744 then
                    93246
                  else
                    93456+212*(s-744)
              else
                if s<749 then
                  if s<747 then
                    93879
                  else
                    94090+212*(s-747)
                else
                  if s<751 then
                    94514+212*(s-749)
                  else
                    94939+213*(s-751)
            else
              if s<759 then
                if s<756 then
                  95365+213*(s-753)
                else
                  96005+214*(s-756)
              else
                if s<762 then
                  if s<760 then
                    96647
                  else
                    96861+215*(s-760)
                else
                  if s<764 then
                    97291+215*(s-762)
                  else
                    97722+216*(s-764)
          else
            if s<779 then
              if s<772 then
                if s<769 then
                  if s<767 then
                    98153
                  else
                    98370+216*(s-767)
                else
                  if s<770 then
                    98803
                  else
                    99019+217*(s-770)
              else
                if s<775 then
                  if s<773 then
                    99454
                  else
                    99671+218*(s-773)
                else
                  if s<777 then
                    100107+218*(s-775)
                  else
                    100544+218*(s-777)
            else
              if s<786 then
                if s<782 then
                  if s<780 then
                    100981
                  else
                    101200+220*(s-780)
                else
                  101639+220*(s-782)
              else
                if s<789 then
                  if s<787 then
                    102520
                  else
                    102741+220*(s-787)
                else
                  if s<791 then
                    103183+221*(s-789)
                  else
                    103626+222*(s-791)
        else
          if s<819 then
            if s<806 then
              if s<799 then
                if s<796 then
                  if s<794 then
                    104070
                  else
                    104292+223*(s-794)
                else
                  if s<797 then
                    104737
                  else
                    104960+224*(s-797)
              else
                if s<802 then
                  105407+224*(s-799)
                else
                  if s<804 then
                    106079+224*(s-802)
                  else
                    106528+225*(s-804)
            else
              if s<812 then
                if s<809 then
                  if s<807 then
                    106978
                  else
                    107203+226*(s-807)
                else
                  107655+226*(s-809)
              else
                if s<815 then
                  108333+227*(s-812)
                else
                  if s<817 then
                    109014+227*(s-815)
                  else
                    109469+228*(s-817)
          else
            if s<832 then
              if s<825 then
                if s<822 then
                  if s<820 then
                    109925
                  else
                    110153+229*(s-820)
                else
                  110611+229*(s-822)
              else
                if s<828 then
                  111298+230*(s-825)
                else
                  if s<830 then
                    111988+230*(s-828)
                  else
                    112449+231*(s-830)
            else
              if s<839 then
                if s<835 then
                  if s<833 then
                    112911
                  else
                    113142+232*(s-833)
                else
                  if s<837 then
                    113605+232*(s-835)
                  else
                    114069+233*(s-837)
              else
                if s<842 then
                  if s<840 then
                    114535
                  else
                    114767+234*(s-840)
                else
                  if s<844 then
                    115234+234*(s-842)
                  else
                    115701+234*(s-844)

private theorem slice_0 :
    FiniteBooleanRows.slice 846 32 (row 106 values) 0=true := by decide +kernel

private theorem slice_1 :
    FiniteBooleanRows.slice 846 32 (row 106 values) 1=true := by decide +kernel

private theorem slice_2 :
    FiniteBooleanRows.slice 846 32 (row 106 values) 2=true := by decide +kernel

private theorem slice_3 :
    FiniteBooleanRows.slice 846 32 (row 106 values) 3=true := by decide +kernel

private theorem slice_4 :
    FiniteBooleanRows.slice 846 32 (row 106 values) 4=true := by decide +kernel

private theorem slice_5 :
    FiniteBooleanRows.slice 846 32 (row 106 values) 5=true := by decide +kernel

private theorem slice_6 :
    FiniteBooleanRows.slice 846 32 (row 106 values) 6=true := by decide +kernel

private theorem slice_7 :
    FiniteBooleanRows.slice 846 32 (row 106 values) 7=true := by decide +kernel

private theorem slice_8 :
    FiniteBooleanRows.slice 846 32 (row 106 values) 8=true := by decide +kernel

private theorem slice_9 :
    FiniteBooleanRows.slice 846 32 (row 106 values) 9=true := by decide +kernel

private theorem slice_10 :
    FiniteBooleanRows.slice 846 32 (row 106 values) 10=true := by decide +kernel

private theorem slice_11 :
    FiniteBooleanRows.slice 846 32 (row 106 values) 11=true := by decide +kernel

private theorem slice_12 :
    FiniteBooleanRows.slice 846 32 (row 106 values) 12=true := by decide +kernel

private theorem slice_13 :
    FiniteBooleanRows.slice 846 32 (row 106 values) 13=true := by decide +kernel

private theorem slice_14 :
    FiniteBooleanRows.slice 846 32 (row 106 values) 14=true := by decide +kernel

private theorem slice_15 :
    FiniteBooleanRows.slice 846 32 (row 106 values) 15=true := by decide +kernel

private theorem slice_16 :
    FiniteBooleanRows.slice 846 32 (row 106 values) 16=true := by decide +kernel

private theorem slice_17 :
    FiniteBooleanRows.slice 846 32 (row 106 values) 17=true := by decide +kernel

private theorem slice_18 :
    FiniteBooleanRows.slice 846 32 (row 106 values) 18=true := by decide +kernel

private theorem slice_19 :
    FiniteBooleanRows.slice 846 32 (row 106 values) 19=true := by decide +kernel

private theorem slice_20 :
    FiniteBooleanRows.slice 846 32 (row 106 values) 20=true := by decide +kernel

private theorem slice_21 :
    FiniteBooleanRows.slice 846 32 (row 106 values) 21=true := by decide +kernel

private theorem slice_22 :
    FiniteBooleanRows.slice 846 32 (row 106 values) 22=true := by decide +kernel

private theorem slice_23 :
    FiniteBooleanRows.slice 846 32 (row 106 values) 23=true := by decide +kernel

private theorem slice_24 :
    FiniteBooleanRows.slice 846 32 (row 106 values) 24=true := by decide +kernel

private theorem slice_25 :
    FiniteBooleanRows.slice 846 32 (row 106 values) 25=true := by decide +kernel

private theorem slice_26 :
    FiniteBooleanRows.slice 846 32 (row 106 values) 26=true := by decide +kernel

private theorem rows : (List.range (order 106+1)).all (row 106 values)=true := by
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

theorem profile : Nonempty (Profile 106) :=
  profile_from_rows 106 values rows (by decide +kernel)

#print axioms profile

end Erdos556External.Even47ProfileData106
