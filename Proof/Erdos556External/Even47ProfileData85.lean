module
import all Erdos556External.Even47ProfileWitness
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini. Private profile certificate for the half-length 85. -/
namespace Erdos556External.Even47ProfileData85

open Erdos556External.Even47Numerics
open Erdos556External.Even47ProfileWitness
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def values (s : Nat) : Nat :=
  if s<339 then
    if s<169 then
      if s<84 then
        if s<42 then
          if s<21 then
            if s<10 then
              if s<5 then
                if s<2 then
                  0+0*(s-0)
                else
                  if s<3 then
                    1
                  else
                    3+3*(s-3)
              else
                if s<7 then
                  10+5*(s-5)
                else
                  if s<8 then
                    21
                  else
                    28+8*(s-8)
            else
              if s<15 then
                if s<12 then
                  45+10*(s-10)
                else
                  if s<13 then
                    66
                  else
                    78+13*(s-13)
              else
                if s<18 then
                  if s<16 then
                    105
                  else
                    120+16*(s-16)
                else
                  if s<19 then
                    153
                  else
                    171+19*(s-19)
          else
            if s<31 then
              if s<26 then
                if s<23 then
                  210+21*(s-21)
                else
                  if s<24 then
                    253
                  else
                    276+24*(s-24)
              else
                if s<28 then
                  325+26*(s-26)
                else
                  if s<29 then
                    378
                  else
                    406+29*(s-29)
            else
              if s<36 then
                if s<33 then
                  465+31*(s-31)
                else
                  if s<34 then
                    528
                  else
                    561+34*(s-34)
              else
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
          if s<63 then
            if s<52 then
              if s<47 then
                if s<44 then
                  861+42*(s-42)
                else
                  if s<45 then
                    946
                  else
                    990+45*(s-45)
              else
                if s<49 then
                  1081+47*(s-47)
                else
                  if s<50 then
                    1176
                  else
                    1225+50*(s-50)
            else
              if s<57 then
                if s<54 then
                  1326+52*(s-52)
                else
                  if s<55 then
                    1431
                  else
                    1485+55*(s-55)
              else
                if s<60 then
                  if s<58 then
                    1596
                  else
                    1653+58*(s-58)
                else
                  if s<61 then
                    1770
                  else
                    1830+61*(s-61)
          else
            if s<73 then
              if s<68 then
                if s<65 then
                  1953+63*(s-63)
                else
                  if s<66 then
                    2080
                  else
                    2145+66*(s-66)
              else
                if s<70 then
                  2278+68*(s-68)
                else
                  if s<71 then
                    2415
                  else
                    2485+71*(s-71)
            else
              if s<78 then
                if s<75 then
                  2628+73*(s-73)
                else
                  if s<76 then
                    2775
                  else
                    2850+76*(s-76)
              else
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
        if s<126 then
          if s<105 then
            if s<94 then
              if s<89 then
                if s<86 then
                  3486+84*(s-84)
                else
                  if s<87 then
                    3655
                  else
                    3741+87*(s-87)
              else
                if s<91 then
                  3916+89*(s-89)
                else
                  if s<92 then
                    4095
                  else
                    4186+92*(s-92)
            else
              if s<99 then
                if s<96 then
                  4371+94*(s-94)
                else
                  if s<97 then
                    4560
                  else
                    4656+97*(s-97)
              else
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
            if s<115 then
              if s<110 then
                if s<107 then
                  5460+105*(s-105)
                else
                  if s<108 then
                    5671
                  else
                    5778+108*(s-108)
              else
                if s<112 then
                  5995+110*(s-110)
                else
                  if s<113 then
                    6216
                  else
                    6328+113*(s-113)
            else
              if s<120 then
                if s<117 then
                  6555+115*(s-115)
                else
                  if s<118 then
                    6786
                  else
                    6903+118*(s-118)
              else
                if s<123 then
                  if s<121 then
                    7140
                  else
                    7260+121*(s-121)
                else
                  if s<124 then
                    7503
                  else
                    7626+124*(s-124)
        else
          if s<147 then
            if s<136 then
              if s<131 then
                if s<128 then
                  7875+126*(s-126)
                else
                  if s<129 then
                    8128
                  else
                    8256+129*(s-129)
              else
                if s<133 then
                  8515+131*(s-131)
                else
                  if s<134 then
                    8778
                  else
                    8911+134*(s-134)
            else
              if s<141 then
                if s<138 then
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
                  if s<145 then
                    10296
                  else
                    10440+145*(s-145)
          else
            if s<158 then
              if s<152 then
                if s<149 then
                  10731+147*(s-147)
                else
                  if s<150 then
                    11026
                  else
                    11175+150*(s-150)
              else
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
              if s<163 then
                if s<160 then
                  12403+158*(s-158)
                else
                  if s<161 then
                    12720
                  else
                    12880+161*(s-161)
              else
                if s<166 then
                  if s<164 then
                    13203
                  else
                    13366+164*(s-164)
                else
                  if s<167 then
                    13695
                  else
                    13861+167*(s-167)
    else
      if s<254 then
        if s<211 then
          if s<190 then
            if s<179 then
              if s<174 then
                if s<171 then
                  14196+1*(s-169)
                else
                  if s<172 then
                    14199
                  else
                    14202+4*(s-172)
              else
                if s<176 then
                  14211+6*(s-174)
                else
                  if s<177 then
                    14224
                  else
                    14232+9*(s-177)
            else
              if s<184 then
                if s<181 then
                  14251+11*(s-179)
                else
                  if s<182 then
                    14274
                  else
                    14287+14*(s-182)
              else
                if s<187 then
                  if s<185 then
                    14316
                  else
                    14332+17*(s-185)
                else
                  if s<188 then
                    14367
                  else
                    14386+20*(s-188)
          else
            if s<200 then
              if s<195 then
                if s<192 then
                  14427+22*(s-190)
                else
                  if s<193 then
                    14472
                  else
                    14496+25*(s-193)
              else
                if s<197 then
                  14547+27*(s-195)
                else
                  if s<198 then
                    14602
                  else
                    14631+30*(s-198)
            else
              if s<205 then
                if s<202 then
                  14692+32*(s-200)
                else
                  if s<203 then
                    14757
                  else
                    14791+35*(s-203)
              else
                if s<208 then
                  if s<206 then
                    14862
                  else
                    14899+38*(s-206)
                else
                  if s<209 then
                    14976
                  else
                    15016+41*(s-209)
        else
          if s<232 then
            if s<221 then
              if s<216 then
                if s<213 then
                  15099+43*(s-211)
                else
                  if s<214 then
                    15186
                  else
                    15231+46*(s-214)
              else
                if s<218 then
                  15324+48*(s-216)
                else
                  if s<219 then
                    15421
                  else
                    15471+51*(s-219)
            else
              if s<226 then
                if s<223 then
                  15574+53*(s-221)
                else
                  if s<224 then
                    15681
                  else
                    15736+56*(s-224)
              else
                if s<229 then
                  if s<227 then
                    15849
                  else
                    15907+59*(s-227)
                else
                  if s<230 then
                    16026
                  else
                    16087+62*(s-230)
          else
            if s<243 then
              if s<237 then
                if s<234 then
                  16212+64*(s-232)
                else
                  if s<235 then
                    16341
                  else
                    16407+67*(s-235)
              else
                if s<240 then
                  if s<238 then
                    16542
                  else
                    16611+70*(s-238)
                else
                  if s<241 then
                    16752
                  else
                    16824+73*(s-241)
            else
              if s<248 then
                if s<245 then
                  16971+75*(s-243)
                else
                  if s<246 then
                    17122
                  else
                    17199+78*(s-246)
              else
                if s<251 then
                  if s<249 then
                    17356
                  else
                    17436+81*(s-249)
                else
                  if s<252 then
                    17599
                  else
                    17682+84*(s-252)
      else
        if s<296 then
          if s<275 then
            if s<264 then
              if s<259 then
                if s<256 then
                  17851+86*(s-254)
                else
                  if s<257 then
                    18024
                  else
                    18112+89*(s-257)
              else
                if s<261 then
                  18291+91*(s-259)
                else
                  if s<262 then
                    18474
                  else
                    18567+94*(s-262)
            else
              if s<269 then
                if s<266 then
                  18756+96*(s-264)
                else
                  if s<267 then
                    18949
                  else
                    19047+99*(s-267)
              else
                if s<272 then
                  if s<270 then
                    19246
                  else
                    19347+102*(s-270)
                else
                  if s<273 then
                    19552
                  else
                    19656+105*(s-273)
          else
            if s<285 then
              if s<280 then
                if s<277 then
                  19867+107*(s-275)
                else
                  if s<278 then
                    20082
                  else
                    20191+110*(s-278)
              else
                if s<282 then
                  20412+112*(s-280)
                else
                  if s<283 then
                    20637
                  else
                    20751+115*(s-283)
            else
              if s<290 then
                if s<287 then
                  20982+117*(s-285)
                else
                  if s<288 then
                    21217
                  else
                    21336+120*(s-288)
              else
                if s<293 then
                  if s<291 then
                    21577
                  else
                    21699+123*(s-291)
                else
                  if s<294 then
                    21946
                  else
                    22071+126*(s-294)
        else
          if s<317 then
            if s<306 then
              if s<301 then
                if s<298 then
                  22324+128*(s-296)
                else
                  if s<299 then
                    22581
                  else
                    22711+131*(s-299)
              else
                if s<303 then
                  22974+133*(s-301)
                else
                  if s<304 then
                    23241
                  else
                    23376+136*(s-304)
            else
              if s<311 then
                if s<308 then
                  23649+138*(s-306)
                else
                  if s<309 then
                    23926
                  else
                    24066+141*(s-309)
              else
                if s<314 then
                  if s<312 then
                    24349
                  else
                    24492+144*(s-312)
                else
                  if s<315 then
                    24781
                  else
                    24927+147*(s-315)
          else
            if s<328 then
              if s<322 then
                if s<319 then
                  25222+149*(s-317)
                else
                  if s<320 then
                    25521
                  else
                    25672+152*(s-320)
              else
                if s<325 then
                  if s<323 then
                    25977
                  else
                    26131+155*(s-323)
                else
                  if s<326 then
                    26442
                  else
                    26599+158*(s-326)
            else
              if s<333 then
                if s<330 then
                  26916+160*(s-328)
                else
                  if s<331 then
                    27237
                  else
                    27399+163*(s-331)
              else
                if s<336 then
                  if s<334 then
                    27726
                  else
                    27891+166*(s-334)
                else
                  if s<337 then
                    28224
                  else
                    28392+169*(s-337)
  else
    if s<508 then
      if s<423 then
        if s<381 then
          if s<360 then
            if s<349 then
              if s<344 then
                if s<341 then
                  28743+90*(s-339)
                else
                  28924+91*(s-341)
              else
                29197+92*(s-344)
            else
              if s<354 then
                if s<351 then
                  29658+93*(s-349)
                else
                  if s<352 then
                    29844
                  else
                    29937+94*(s-352)
              else
                if s<357 then
                  30125+94*(s-354)
                else
                  30408+95*(s-357)
          else
            if s<370 then
              if s<365 then
                30693+96*(s-360)
              else
                if s<367 then
                  31174+97*(s-365)
                else
                  if s<368 then
                    31368
                  else
                    31465+98*(s-368)
            else
              if s<375 then
                if s<372 then
                  31661+98*(s-370)
                else
                  31857+99*(s-372)
              else
                if s<378 then
                  if s<376 then
                    32154
                  else
                    32253+100*(s-376)
                else
                  32453+100*(s-378)
        else
          if s<402 then
            if s<391 then
              if s<386 then
                if s<383 then
                  32754+101*(s-381)
                else
                  if s<384 then
                    32956
                  else
                    33057+102*(s-384)
              else
                if s<388 then
                  33261+102*(s-386)
                else
                  33465+103*(s-388)
            else
              if s<396 then
                if s<393 then
                  33774+103*(s-391)
                else
                  33981+104*(s-393)
              else
                if s<399 then
                  34293+105*(s-396)
                else
                  if s<400 then
                    34608
                  else
                    34713+106*(s-400)
          else
            if s<412 then
              if s<407 then
                if s<404 then
                  34925+106*(s-402)
                else
                  35137+107*(s-404)
              else
                if s<409 then
                  35458+107*(s-407)
                else
                  35673+108*(s-409)
            else
              if s<417 then
                35997+109*(s-412)
              else
                if s<420 then
                  36543+110*(s-417)
                else
                  36873+111*(s-420)
      else
        if s<465 then
          if s<444 then
            if s<433 then
              if s<428 then
                if s<425 then
                  37206+111*(s-423)
                else
                  37429+112*(s-425)
              else
                37765+113*(s-428)
            else
              if s<438 then
                if s<435 then
                  38331+114*(s-433)
                else
                  if s<436 then
                    38559
                  else
                    38673+115*(s-436)
              else
                if s<441 then
                  38903+115*(s-438)
                else
                  39249+116*(s-441)
          else
            if s<454 then
              if s<449 then
                39597+117*(s-444)
              else
                if s<451 then
                  40183+118*(s-449)
                else
                  if s<452 then
                    40419
                  else
                    40537+119*(s-452)
            else
              if s<459 then
                if s<456 then
                  40775+119*(s-454)
                else
                  41013+120*(s-456)
              else
                if s<462 then
                  if s<460 then
                    41373
                  else
                    41493+121*(s-460)
                else
                  41735+121*(s-462)
        else
          if s<486 then
            if s<475 then
              if s<470 then
                if s<467 then
                  42099+122*(s-465)
                else
                  if s<468 then
                    42343
                  else
                    42465+123*(s-468)
              else
                if s<472 then
                  42711+123*(s-470)
                else
                  42957+124*(s-472)
            else
              if s<480 then
                if s<477 then
                  43329+124*(s-475)
                else
                  43578+125*(s-477)
              else
                if s<483 then
                  43953+126*(s-480)
                else
                  if s<484 then
                    44331
                  else
                    44457+127*(s-484)
          else
            if s<497 then
              if s<491 then
                if s<488 then
                  44711+127*(s-486)
                else
                  44965+128*(s-488)
              else
                if s<494 then
                  if s<492 then
                    45349
                  else
                    45477+129*(s-492)
                else
                  45735+129*(s-494)
            else
              if s<502 then
                if s<499 then
                  46123+130*(s-497)
                else
                  if s<500 then
                    46383
                  else
                    46513+131*(s-500)
              else
                if s<505 then
                  46775+131*(s-502)
                else
                  47169+132*(s-505)
    else
      if s<593 then
        if s<550 then
          if s<529 then
            if s<518 then
              if s<513 then
                47565+133*(s-508)
              else
                if s<515 then
                  48231+134*(s-513)
                else
                  if s<516 then
                    48499
                  else
                    48633+135*(s-516)
            else
              if s<523 then
                if s<520 then
                  48903+135*(s-518)
                else
                  49173+136*(s-520)
              else
                if s<526 then
                  if s<524 then
                    49581
                  else
                    49717+137*(s-524)
                else
                  49991+137*(s-526)
          else
            if s<539 then
              if s<534 then
                if s<531 then
                  50403+138*(s-529)
                else
                  if s<532 then
                    50679
                  else
                    50817+139*(s-532)
              else
                if s<536 then
                  51095+139*(s-534)
                else
                  51373+140*(s-536)
            else
              if s<544 then
                if s<541 then
                  51793+140*(s-539)
                else
                  52074+141*(s-541)
              else
                if s<547 then
                  52497+142*(s-544)
                else
                  if s<548 then
                    52923
                  else
                    53065+143*(s-548)
        else
          if s<571 then
            if s<560 then
              if s<555 then
                if s<552 then
                  53351+143*(s-550)
                else
                  53637+144*(s-552)
              else
                if s<557 then
                  54069+144*(s-555)
                else
                  54358+145*(s-557)
            else
              if s<565 then
                54793+146*(s-560)
              else
                if s<568 then
                  55524+147*(s-565)
                else
                  55965+148*(s-568)
          else
            if s<582 then
              if s<576 then
                if s<573 then
                  56409+148*(s-571)
                else
                  56706+149*(s-573)
              else
                if s<579 then
                  57153+150*(s-576)
                else
                  if s<580 then
                    57603
                  else
                    57753+151*(s-580)
            else
              if s<587 then
                if s<584 then
                  58055+151*(s-582)
                else
                  58357+152*(s-584)
              else
                if s<590 then
                  if s<588 then
                    58813
                  else
                    58965+153*(s-588)
                else
                  59271+153*(s-590)
      else
        if s<635 then
          if s<614 then
            if s<603 then
              if s<598 then
                if s<595 then
                  59731+154*(s-593)
                else
                  if s<596 then
                    60039
                  else
                    60193+155*(s-596)
              else
                if s<600 then
                  60503+155*(s-598)
                else
                  60813+156*(s-600)
            else
              if s<608 then
                if s<605 then
                  61281+156*(s-603)
                else
                  61594+157*(s-605)
              else
                if s<611 then
                  62065+158*(s-608)
                else
                  if s<612 then
                    62539
                  else
                    62697+168*(s-612)
          else
            if s<624 then
              if s<619 then
                if s<616 then
                  63038+173*(s-614)
                else
                  if s<617 then
                    63385
                  else
                    63558+174*(s-617)
              else
                if s<621 then
                  63907+174*(s-619)
                else
                  64256+175*(s-621)
            else
              if s<629 then
                64781+176*(s-624)
              else
                if s<632 then
                  65661+177*(s-629)
                else
                  if s<633 then
                    66192
                  else
                    66370+177*(s-633)
        else
          if s<656 then
            if s<645 then
              if s<640 then
                if s<637 then
                  66725+178*(s-635)
                else
                  if s<638 then
                    67082
                  else
                    67260+179*(s-638)
              else
                if s<642 then
                  67618+179*(s-640)
                else
                  67977+180*(s-642)
            else
              if s<650 then
                if s<647 then
                  68517+180*(s-645)
                else
                  68878+181*(s-647)
              else
                69421+182*(s-650)
          else
            if s<667 then
              if s<661 then
                if s<658 then
                  70514+183*(s-656)
                else
                  if s<659 then
                    70880
                  else
                    71064+183*(s-659)
              else
                if s<664 then
                  if s<662 then
                    71431
                  else
                    71615+185*(s-662)
                else
                  71984+185*(s-664)
            else
              if s<672 then
                if s<669 then
                  72539+186*(s-667)
                else
                  72910+186*(s-669)
              else
                if s<675 then
                  if s<673 then
                    73469
                  else
                    73655+187*(s-673)
                else
                  if s<676 then
                    74029
                  else
                    74217+187*(s-676)

private theorem slice_0 :
    FiniteBooleanRows.slice 678 32 (row 85 values) 0=true := by decide +kernel

private theorem slice_1 :
    FiniteBooleanRows.slice 678 32 (row 85 values) 1=true := by decide +kernel

private theorem slice_2 :
    FiniteBooleanRows.slice 678 32 (row 85 values) 2=true := by decide +kernel

private theorem slice_3 :
    FiniteBooleanRows.slice 678 32 (row 85 values) 3=true := by decide +kernel

private theorem slice_4 :
    FiniteBooleanRows.slice 678 32 (row 85 values) 4=true := by decide +kernel

private theorem slice_5 :
    FiniteBooleanRows.slice 678 32 (row 85 values) 5=true := by decide +kernel

private theorem slice_6 :
    FiniteBooleanRows.slice 678 32 (row 85 values) 6=true := by decide +kernel

private theorem slice_7 :
    FiniteBooleanRows.slice 678 32 (row 85 values) 7=true := by decide +kernel

private theorem slice_8 :
    FiniteBooleanRows.slice 678 32 (row 85 values) 8=true := by decide +kernel

private theorem slice_9 :
    FiniteBooleanRows.slice 678 32 (row 85 values) 9=true := by decide +kernel

private theorem slice_10 :
    FiniteBooleanRows.slice 678 32 (row 85 values) 10=true := by decide +kernel

private theorem slice_11 :
    FiniteBooleanRows.slice 678 32 (row 85 values) 11=true := by decide +kernel

private theorem slice_12 :
    FiniteBooleanRows.slice 678 32 (row 85 values) 12=true := by decide +kernel

private theorem slice_13 :
    FiniteBooleanRows.slice 678 32 (row 85 values) 13=true := by decide +kernel

private theorem slice_14 :
    FiniteBooleanRows.slice 678 32 (row 85 values) 14=true := by decide +kernel

private theorem slice_15 :
    FiniteBooleanRows.slice 678 32 (row 85 values) 15=true := by decide +kernel

private theorem slice_16 :
    FiniteBooleanRows.slice 678 32 (row 85 values) 16=true := by decide +kernel

private theorem slice_17 :
    FiniteBooleanRows.slice 678 32 (row 85 values) 17=true := by decide +kernel

private theorem slice_18 :
    FiniteBooleanRows.slice 678 32 (row 85 values) 18=true := by decide +kernel

private theorem slice_19 :
    FiniteBooleanRows.slice 678 32 (row 85 values) 19=true := by decide +kernel

private theorem slice_20 :
    FiniteBooleanRows.slice 678 32 (row 85 values) 20=true := by decide +kernel

private theorem slice_21 :
    FiniteBooleanRows.slice 678 32 (row 85 values) 21=true := by decide +kernel

private theorem rows : (List.range (order 85+1)).all (row 85 values)=true := by
  apply FiniteBooleanRows.of_slices (width := 32) (by decide)
  intro i within
  change i<22 at within
  have possible : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14
    ∨ i=15 ∨ i=16 ∨ i=17 ∨ i=18 ∨ i=19 ∨ i=20 ∨ i=21 := by omega
  rcases possible with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

theorem profile : Nonempty (Profile 85) :=
  profile_from_rows 85 values rows (by decide +kernel)

#print axioms profile

end Erdos556External.Even47ProfileData85
