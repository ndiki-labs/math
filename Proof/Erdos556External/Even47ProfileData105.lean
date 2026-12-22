module
import all Erdos556External.Even47ProfileWitness
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini. Private profile certificate for the half-length 105. -/
namespace Erdos556External.Even47ProfileData105

open Erdos556External.Even47Numerics
open Erdos556External.Even47ProfileWitness
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def values (s : Nat) : Nat :=
  if s<419 then
    if s<209 then
      if s<104 then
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
              if s<97 then
                if s<94 then
                  if s<92 then
                    4095
                  else
                    4186+92*(s-92)
                else
                  if s<95 then
                    4371
                  else
                    4465+95*(s-95)
              else
                if s<100 then
                  if s<98 then
                    4656
                  else
                    4753+98*(s-98)
                else
                  if s<102 then
                    4950+100*(s-100)
                  else
                    5151+102*(s-102)
      else
        if s<156 then
          if s<130 then
            if s<117 then
              if s<110 then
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
                if s<113 then
                  if s<111 then
                    5995
                  else
                    6105+111*(s-111)
                else
                  if s<115 then
                    6328+113*(s-113)
                  else
                    6555+115*(s-115)
            else
              if s<123 then
                if s<120 then
                  if s<118 then
                    6786
                  else
                    6903+118*(s-118)
                else
                  if s<121 then
                    7140
                  else
                    7260+121*(s-121)
              else
                if s<126 then
                  if s<124 then
                    7503
                  else
                    7626+124*(s-124)
                else
                  if s<128 then
                    7875+126*(s-126)
                  else
                    8128+128*(s-128)
          else
            if s<143 then
              if s<136 then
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
                  if s<154 then
                    11476+152*(s-152)
                  else
                    11781+154*(s-154)
        else
          if s<182 then
            if s<169 then
              if s<162 then
                if s<159 then
                  if s<157 then
                    12090
                  else
                    12246+157*(s-157)
                else
                  if s<160 then
                    12561
                  else
                    12720+160*(s-160)
              else
                if s<165 then
                  if s<163 then
                    13041
                  else
                    13203+163*(s-163)
                else
                  if s<167 then
                    13530+165*(s-165)
                  else
                    13861+167*(s-167)
            else
              if s<175 then
                if s<172 then
                  if s<170 then
                    14196
                  else
                    14365+170*(s-170)
                else
                  if s<173 then
                    14706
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
            if s<195 then
              if s<188 then
                if s<185 then
                  if s<183 then
                    16471
                  else
                    16653+183*(s-183)
                else
                  if s<186 then
                    17020
                  else
                    17205+186*(s-186)
              else
                if s<191 then
                  if s<189 then
                    17578
                  else
                    17766+189*(s-189)
                else
                  if s<193 then
                    18145+191*(s-191)
                  else
                    18528+193*(s-193)
            else
              if s<202 then
                if s<198 then
                  if s<196 then
                    18915
                  else
                    19110+196*(s-196)
                else
                  if s<200 then
                    19503+198*(s-198)
                  else
                    19900+200*(s-200)
              else
                if s<205 then
                  if s<203 then
                    20301
                  else
                    20503+203*(s-203)
                else
                  if s<207 then
                    20910+205*(s-205)
                  else
                    21321+207*(s-207)
    else
      if s<314 then
        if s<261 then
          if s<235 then
            if s<222 then
              if s<215 then
                if s<212 then
                  if s<210 then
                    21736
                  else
                    21737+2*(s-210)
                else
                  if s<213 then
                    21742
                  else
                    21746+5*(s-213)
              else
                if s<218 then
                  if s<216 then
                    21757
                  else
                    21764+8*(s-216)
                else
                  if s<220 then
                    21781+10*(s-218)
                  else
                    21802+12*(s-220)
            else
              if s<228 then
                if s<225 then
                  if s<223 then
                    21827
                  else
                    21841+15*(s-223)
                else
                  if s<226 then
                    21872
                  else
                    21889+18*(s-226)
              else
                if s<231 then
                  if s<229 then
                    21926
                  else
                    21946+21*(s-229)
                else
                  if s<233 then
                    21989+23*(s-231)
                  else
                    22036+25*(s-233)
          else
            if s<248 then
              if s<241 then
                if s<238 then
                  if s<236 then
                    22087
                  else
                    22114+28*(s-236)
                else
                  if s<239 then
                    22171
                  else
                    22201+31*(s-239)
              else
                if s<244 then
                  if s<242 then
                    22264
                  else
                    22297+34*(s-242)
                else
                  if s<246 then
                    22366+36*(s-244)
                  else
                    22439+38*(s-246)
            else
              if s<254 then
                if s<251 then
                  if s<249 then
                    22516
                  else
                    22556+41*(s-249)
                else
                  if s<252 then
                    22639
                  else
                    22682+44*(s-252)
              else
                if s<257 then
                  if s<255 then
                    22771
                  else
                    22817+47*(s-255)
                else
                  if s<259 then
                    22912+49*(s-257)
                  else
                    23011+51*(s-259)
        else
          if s<287 then
            if s<274 then
              if s<267 then
                if s<264 then
                  if s<262 then
                    23114
                  else
                    23167+54*(s-262)
                else
                  if s<265 then
                    23276
                  else
                    23332+57*(s-265)
              else
                if s<270 then
                  if s<268 then
                    23447
                  else
                    23506+60*(s-268)
                else
                  if s<272 then
                    23627+62*(s-270)
                  else
                    23752+64*(s-272)
            else
              if s<280 then
                if s<277 then
                  if s<275 then
                    23881
                  else
                    23947+67*(s-275)
                else
                  if s<278 then
                    24082
                  else
                    24151+70*(s-278)
              else
                if s<283 then
                  if s<281 then
                    24292
                  else
                    24364+73*(s-281)
                else
                  if s<285 then
                    24511+75*(s-283)
                  else
                    24662+77*(s-285)
          else
            if s<300 then
              if s<293 then
                if s<290 then
                  if s<288 then
                    24817
                  else
                    24896+80*(s-288)
                else
                  if s<291 then
                    25057
                  else
                    25139+83*(s-291)
              else
                if s<296 then
                  if s<294 then
                    25306
                  else
                    25391+86*(s-294)
                else
                  if s<298 then
                    25564+88*(s-296)
                  else
                    25741+90*(s-298)
            else
              if s<307 then
                if s<303 then
                  if s<301 then
                    25922
                  else
                    26014+93*(s-301)
                else
                  if s<305 then
                    26201+95*(s-303)
                  else
                    26392+97*(s-305)
              else
                if s<310 then
                  if s<308 then
                    26587
                  else
                    26686+100*(s-308)
                else
                  if s<312 then
                    26887+102*(s-310)
                  else
                    27092+104*(s-312)
      else
        if s<366 then
          if s<340 then
            if s<327 then
              if s<320 then
                if s<317 then
                  if s<315 then
                    27301
                  else
                    27407+107*(s-315)
                else
                  if s<318 then
                    27622
                  else
                    27731+110*(s-318)
              else
                if s<323 then
                  if s<321 then
                    27952
                  else
                    28064+113*(s-321)
                else
                  if s<325 then
                    28291+115*(s-323)
                  else
                    28522+117*(s-325)
            else
              if s<333 then
                if s<330 then
                  if s<328 then
                    28757
                  else
                    28876+120*(s-328)
                else
                  if s<331 then
                    29117
                  else
                    29239+123*(s-331)
              else
                if s<336 then
                  if s<334 then
                    29486
                  else
                    29611+126*(s-334)
                else
                  if s<338 then
                    29864+128*(s-336)
                  else
                    30121+130*(s-338)
          else
            if s<353 then
              if s<346 then
                if s<343 then
                  if s<341 then
                    30382
                  else
                    30514+133*(s-341)
                else
                  if s<344 then
                    30781
                  else
                    30916+136*(s-344)
              else
                if s<349 then
                  if s<347 then
                    31189
                  else
                    31327+139*(s-347)
                else
                  if s<351 then
                    31606+141*(s-349)
                  else
                    31889+143*(s-351)
            else
              if s<359 then
                if s<356 then
                  if s<354 then
                    32176
                  else
                    32321+146*(s-354)
                else
                  if s<357 then
                    32614
                  else
                    32762+149*(s-357)
              else
                if s<362 then
                  if s<360 then
                    33061
                  else
                    33212+152*(s-360)
                else
                  if s<364 then
                    33517+154*(s-362)
                  else
                    33826+156*(s-364)
        else
          if s<392 then
            if s<379 then
              if s<372 then
                if s<369 then
                  if s<367 then
                    34139
                  else
                    34297+159*(s-367)
                else
                  if s<370 then
                    34616
                  else
                    34777+162*(s-370)
              else
                if s<375 then
                  if s<373 then
                    35102
                  else
                    35266+165*(s-373)
                else
                  if s<377 then
                    35597+167*(s-375)
                  else
                    35932+169*(s-377)
            else
              if s<385 then
                if s<382 then
                  if s<380 then
                    36271
                  else
                    36442+172*(s-380)
                else
                  if s<383 then
                    36787
                  else
                    36961+175*(s-383)
              else
                if s<388 then
                  if s<386 then
                    37312
                  else
                    37489+178*(s-386)
                else
                  if s<390 then
                    37846+180*(s-388)
                  else
                    38207+182*(s-390)
          else
            if s<405 then
              if s<398 then
                if s<395 then
                  if s<393 then
                    38572
                  else
                    38756+185*(s-393)
                else
                  if s<396 then
                    39127
                  else
                    39314+188*(s-396)
              else
                if s<401 then
                  if s<399 then
                    39691
                  else
                    39881+191*(s-399)
                else
                  if s<403 then
                    40264+193*(s-401)
                  else
                    40651+195*(s-403)
            else
              if s<412 then
                if s<408 then
                  if s<406 then
                    41042
                  else
                    41239+198*(s-406)
                else
                  if s<410 then
                    41636+200*(s-408)
                  else
                    42037+202*(s-410)
              else
                if s<415 then
                  if s<413 then
                    42442
                  else
                    42646+205*(s-413)
                else
                  if s<417 then
                    43057+207*(s-415)
                  else
                    43472+209*(s-417)
  else
    if s<628 then
      if s<523 then
        if s<471 then
          if s<445 then
            if s<432 then
              if s<425 then
                if s<422 then
                  if s<420 then
                    43823
                  else
                    43933+111*(s-420)
                else
                  44155+111*(s-422)
              else
                if s<428 then
                  44489+112*(s-425)
                else
                  44825+113*(s-428)
            else
              if s<438 then
                if s<435 then
                  45277+114*(s-432)
                else
                  if s<436 then
                    45619
                  else
                    45733+115*(s-436)
              else
                if s<441 then
                  45963+115*(s-438)
                else
                  46309+116*(s-441)
          else
            if s<458 then
              if s<451 then
                if s<448 then
                  46774+117*(s-445)
                else
                  47125+118*(s-448)
              else
                if s<454 then
                  if s<452 then
                    47479
                  else
                    47597+119*(s-452)
                else
                  if s<456 then
                    47835+119*(s-454)
                  else
                    48073+120*(s-456)
            else
              if s<464 then
                if s<461 then
                  48313+120*(s-458)
                else
                  48674+121*(s-461)
              else
                if s<467 then
                  49037+122*(s-464)
                else
                  if s<469 then
                    49403+122*(s-467)
                  else
                    49648+123*(s-469)
        else
          if s<497 then
            if s<484 then
              if s<477 then
                if s<474 then
                  if s<472 then
                    49894
                  else
                    50017+124*(s-472)
                else
                  50265+124*(s-474)
              else
                if s<480 then
                  50638+125*(s-477)
                else
                  51013+126*(s-480)
            else
              if s<490 then
                if s<487 then
                  51517+127*(s-484)
                else
                  if s<488 then
                    51898
                  else
                    52025+128*(s-488)
              else
                if s<493 then
                  52281+128*(s-490)
                else
                  52666+129*(s-493)
          else
            if s<510 then
              if s<503 then
                if s<500 then
                  53183+130*(s-497)
                else
                  53573+131*(s-500)
              else
                if s<506 then
                  if s<504 then
                    53966
                  else
                    54097+132*(s-504)
                else
                  if s<508 then
                    54361+132*(s-506)
                  else
                    54625+133*(s-508)
            else
              if s<516 then
                if s<513 then
                  54891+133*(s-510)
                else
                  55291+134*(s-513)
              else
                if s<519 then
                  55693+135*(s-516)
                else
                  if s<521 then
                    56098+135*(s-519)
                  else
                    56369+136*(s-521)
      else
        if s<575 then
          if s<549 then
            if s<536 then
              if s<529 then
                if s<526 then
                  if s<524 then
                    56641
                  else
                    56777+137*(s-524)
                else
                  57051+137*(s-526)
              else
                if s<532 then
                  57463+138*(s-529)
                else
                  57877+139*(s-532)
            else
              if s<542 then
                if s<539 then
                  58433+140*(s-536)
                else
                  if s<540 then
                    58853
                  else
                    58993+141*(s-540)
              else
                if s<545 then
                  59275+141*(s-542)
                else
                  59699+142*(s-545)
          else
            if s<562 then
              if s<555 then
                if s<552 then
                  60268+143*(s-549)
                else
                  60697+144*(s-552)
              else
                if s<558 then
                  if s<556 then
                    61129
                  else
                    61273+145*(s-556)
                else
                  if s<560 then
                    61563+145*(s-558)
                  else
                    61853+146*(s-560)
            else
              if s<568 then
                if s<565 then
                  62145+146*(s-562)
                else
                  62584+147*(s-565)
              else
                if s<571 then
                  63025+148*(s-568)
                else
                  if s<573 then
                    63469+148*(s-571)
                  else
                    63766+149*(s-573)
        else
          if s<601 then
            if s<588 then
              if s<581 then
                if s<578 then
                  if s<576 then
                    64064
                  else
                    64213+150*(s-576)
                else
                  64513+150*(s-578)
              else
                if s<584 then
                  64964+151*(s-581)
                else
                  65417+152*(s-584)
            else
              if s<594 then
                if s<591 then
                  66025+153*(s-588)
                else
                  if s<592 then
                    66484
                  else
                    66637+154*(s-592)
              else
                if s<597 then
                  66945+154*(s-594)
                else
                  67408+155*(s-597)
          else
            if s<614 then
              if s<607 then
                if s<604 then
                  68029+156*(s-601)
                else
                  68497+157*(s-604)
              else
                if s<610 then
                  if s<608 then
                    68968
                  else
                    69125+158*(s-608)
                else
                  if s<612 then
                    69441+158*(s-610)
                  else
                    69757+159*(s-612)
            else
              if s<621 then
                if s<617 then
                  70075+159*(s-614)
                else
                  70553+160*(s-617)
              else
                if s<624 then
                  71194+161*(s-621)
                else
                  71677+162*(s-624)
    else
      if s<733 then
        if s<680 then
          if s<654 then
            if s<641 then
              if s<634 then
                if s<631 then
                  72325+163*(s-628)
                else
                  if s<632 then
                    72814
                  else
                    72977+164*(s-632)
              else
                if s<637 then
                  73305+164*(s-634)
                else
                  73798+165*(s-637)
            else
              if s<647 then
                if s<644 then
                  74459+166*(s-641)
                else
                  74957+167*(s-644)
              else
                if s<650 then
                  if s<648 then
                    75458
                  else
                    75625+168*(s-648)
                else
                  if s<652 then
                    75961+168*(s-650)
                  else
                    76297+169*(s-652)
          else
            if s<667 then
              if s<660 then
                if s<657 then
                  76635+169*(s-654)
                else
                  77143+170*(s-657)
              else
                if s<663 then
                  77653+171*(s-660)
                else
                  if s<665 then
                    78166+171*(s-663)
                  else
                    78509+172*(s-665)
            else
              if s<673 then
                if s<670 then
                  if s<668 then
                    78853
                  else
                    79025+173*(s-668)
                else
                  79371+173*(s-670)
              else
                if s<676 then
                  79891+174*(s-673)
                else
                  80413+175*(s-676)
        else
          if s<706 then
            if s<693 then
              if s<686 then
                if s<683 then
                  81113+176*(s-680)
                else
                  if s<684 then
                    81641
                  else
                    81817+177*(s-684)
              else
                if s<689 then
                  82171+177*(s-686)
                else
                  82703+178*(s-689)
            else
              if s<699 then
                if s<696 then
                  83416+179*(s-693)
                else
                  83953+180*(s-696)
              else
                if s<702 then
                  if s<700 then
                    84493
                  else
                    84673+181*(s-700)
                else
                  if s<704 then
                    85035+181*(s-702)
                  else
                    85397+182*(s-704)
          else
            if s<719 then
              if s<712 then
                if s<709 then
                  85761+182*(s-706)
                else
                  86308+183*(s-709)
              else
                if s<715 then
                  86857+184*(s-712)
                else
                  if s<717 then
                    87409+184*(s-715)
                  else
                    87778+185*(s-717)
            else
              if s<726 then
                if s<722 then
                  if s<720 then
                    88148
                  else
                    88333+186*(s-720)
                else
                  if s<724 then
                    88705+186*(s-722)
                  else
                    89077+187*(s-724)
              else
                if s<729 then
                  if s<727 then
                    89451
                  else
                    89638+194*(s-727)
                else
                  if s<731 then
                    90039+207*(s-729)
                  else
                    90454+207*(s-731)
      else
        if s<785 then
          if s<759 then
            if s<746 then
              if s<739 then
                if s<736 then
                  if s<734 then
                    90869
                  else
                    91077+209*(s-734)
                else
                  91494+209*(s-736)
              else
                if s<742 then
                  if s<740 then
                    92122
                  else
                    92331+210*(s-740)
                else
                  if s<744 then
                    92751+210*(s-742)
                  else
                    93172+211*(s-744)
            else
              if s<752 then
                if s<749 then
                  93594+211*(s-746)
                else
                  94228+212*(s-749)
              else
                if s<755 then
                  if s<753 then
                    94864
                  else
                    95077+212*(s-753)
                else
                  if s<757 then
                    95502+214*(s-755)
                  else
                    95929+214*(s-757)
          else
            if s<772 then
              if s<765 then
                if s<762 then
                  96357+214*(s-759)
                else
                  97000+215*(s-762)
              else
                if s<768 then
                  if s<766 then
                    97645
                  else
                    97861+215*(s-766)
                else
                  if s<770 then
                    98292+216*(s-768)
                  else
                    98725+217*(s-770)
            else
              if s<778 then
                if s<775 then
                  99159+217*(s-772)
                else
                  if s<776 then
                    99811
                  else
                    100028+219*(s-776)
              else
                if s<781 then
                  if s<779 then
                    100465
                  else
                    100683+219*(s-779)
                else
                  if s<783 then
                    101121+219*(s-781)
                  else
                    101560+219*(s-783)
        else
          if s<811 then
            if s<798 then
              if s<791 then
                if s<788 then
                  if s<786 then
                    101999
                  else
                    102219+221*(s-786)
                else
                  102660+221*(s-788)
              else
                if s<794 then
                  103323+222*(s-791)
                else
                  if s<796 then
                    103989+222*(s-794)
                  else
                    104433+223*(s-796)
            else
              if s<804 then
                if s<801 then
                  104879+223*(s-798)
                else
                  if s<802 then
                    105549
                  else
                    105772+224*(s-802)
              else
                if s<807 then
                  if s<805 then
                    106221
                  else
                    106445+225*(s-805)
                else
                  if s<809 then
                    106895+225*(s-807)
                  else
                    107345+226*(s-809)
          else
            if s<824 then
              if s<817 then
                if s<814 then
                  107797+226*(s-811)
                else
                  108476+227*(s-814)
              else
                if s<820 then
                  if s<818 then
                    109157
                  else
                    109384+228*(s-818)
                else
                  if s<822 then
                    109840+228*(s-820)
                  else
                    110296+229*(s-822)
            else
              if s<831 then
                if s<827 then
                  110754+229*(s-824)
                else
                  111442+230*(s-827)
              else
                if s<834 then
                  112362+231*(s-831)
                else
                  if s<836 then
                    113055+231*(s-834)
                  else
                    113518+232*(s-836)

private theorem slice_0 :
    FiniteBooleanRows.slice 838 32 (row 105 values) 0=true := by decide +kernel

private theorem slice_1 :
    FiniteBooleanRows.slice 838 32 (row 105 values) 1=true := by decide +kernel

private theorem slice_2 :
    FiniteBooleanRows.slice 838 32 (row 105 values) 2=true := by decide +kernel

private theorem slice_3 :
    FiniteBooleanRows.slice 838 32 (row 105 values) 3=true := by decide +kernel

private theorem slice_4 :
    FiniteBooleanRows.slice 838 32 (row 105 values) 4=true := by decide +kernel

private theorem slice_5 :
    FiniteBooleanRows.slice 838 32 (row 105 values) 5=true := by decide +kernel

private theorem slice_6 :
    FiniteBooleanRows.slice 838 32 (row 105 values) 6=true := by decide +kernel

private theorem slice_7 :
    FiniteBooleanRows.slice 838 32 (row 105 values) 7=true := by decide +kernel

private theorem slice_8 :
    FiniteBooleanRows.slice 838 32 (row 105 values) 8=true := by decide +kernel

private theorem slice_9 :
    FiniteBooleanRows.slice 838 32 (row 105 values) 9=true := by decide +kernel

private theorem slice_10 :
    FiniteBooleanRows.slice 838 32 (row 105 values) 10=true := by decide +kernel

private theorem slice_11 :
    FiniteBooleanRows.slice 838 32 (row 105 values) 11=true := by decide +kernel

private theorem slice_12 :
    FiniteBooleanRows.slice 838 32 (row 105 values) 12=true := by decide +kernel

private theorem slice_13 :
    FiniteBooleanRows.slice 838 32 (row 105 values) 13=true := by decide +kernel

private theorem slice_14 :
    FiniteBooleanRows.slice 838 32 (row 105 values) 14=true := by decide +kernel

private theorem slice_15 :
    FiniteBooleanRows.slice 838 32 (row 105 values) 15=true := by decide +kernel

private theorem slice_16 :
    FiniteBooleanRows.slice 838 32 (row 105 values) 16=true := by decide +kernel

private theorem slice_17 :
    FiniteBooleanRows.slice 838 32 (row 105 values) 17=true := by decide +kernel

private theorem slice_18 :
    FiniteBooleanRows.slice 838 32 (row 105 values) 18=true := by decide +kernel

private theorem slice_19 :
    FiniteBooleanRows.slice 838 32 (row 105 values) 19=true := by decide +kernel

private theorem slice_20 :
    FiniteBooleanRows.slice 838 32 (row 105 values) 20=true := by decide +kernel

private theorem slice_21 :
    FiniteBooleanRows.slice 838 32 (row 105 values) 21=true := by decide +kernel

private theorem slice_22 :
    FiniteBooleanRows.slice 838 32 (row 105 values) 22=true := by decide +kernel

private theorem slice_23 :
    FiniteBooleanRows.slice 838 32 (row 105 values) 23=true := by decide +kernel

private theorem slice_24 :
    FiniteBooleanRows.slice 838 32 (row 105 values) 24=true := by decide +kernel

private theorem slice_25 :
    FiniteBooleanRows.slice 838 32 (row 105 values) 25=true := by decide +kernel

private theorem slice_26 :
    FiniteBooleanRows.slice 838 32 (row 105 values) 26=true := by decide +kernel

private theorem rows : (List.range (order 105+1)).all (row 105 values)=true := by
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

theorem profile : Nonempty (Profile 105) :=
  profile_from_rows 105 values rows (by decide +kernel)

#print axioms profile

end Erdos556External.Even47ProfileData105
