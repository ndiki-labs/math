module
import all Erdos556External.Even47ProfileWitness
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini. Private profile certificate for the half-length 87. -/
namespace Erdos556External.Even47ProfileData87

open Erdos556External.Even47Numerics
open Erdos556External.Even47ProfileWitness
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def values (s : Nat) : Nat :=
  if s<347 then
    if s<173 then
      if s<86 then
        if s<43 then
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
            if s<32 then
              if s<26 then
                if s<23 then
                  210+21*(s-21)
                else
                  if s<24 then
                    253
                  else
                    276+24*(s-24)
              else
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
              if s<37 then
                if s<34 then
                  496+32*(s-32)
                else
                  if s<35 then
                    561
                  else
                    595+35*(s-35)
              else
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
          if s<64 then
            if s<53 then
              if s<48 then
                if s<45 then
                  903+43*(s-43)
                else
                  if s<46 then
                    990
                  else
                    1035+46*(s-46)
              else
                if s<50 then
                  1128+48*(s-48)
                else
                  if s<51 then
                    1225
                  else
                    1275+51*(s-51)
            else
              if s<58 then
                if s<55 then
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
                  if s<62 then
                    1830
                  else
                    1891+62*(s-62)
          else
            if s<75 then
              if s<69 then
                if s<66 then
                  2016+64*(s-64)
                else
                  if s<67 then
                    2145
                  else
                    2211+67*(s-67)
              else
                if s<72 then
                  if s<70 then
                    2346
                  else
                    2415+70*(s-70)
                else
                  if s<73 then
                    2556
                  else
                    2628+73*(s-73)
            else
              if s<80 then
                if s<77 then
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
        if s<129 then
          if s<107 then
            if s<96 then
              if s<91 then
                if s<88 then
                  3655+86*(s-86)
                else
                  if s<89 then
                    3828
                  else
                    3916+89*(s-89)
              else
                if s<93 then
                  4095+91*(s-91)
                else
                  if s<94 then
                    4278
                  else
                    4371+94*(s-94)
            else
              if s<101 then
                if s<98 then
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
            if s<118 then
              if s<112 then
                if s<109 then
                  5671+107*(s-107)
                else
                  if s<110 then
                    5886
                  else
                    5995+110*(s-110)
              else
                if s<115 then
                  if s<113 then
                    6216
                  else
                    6328+113*(s-113)
                else
                  if s<116 then
                    6555
                  else
                    6670+116*(s-116)
            else
              if s<123 then
                if s<120 then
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
                  if s<127 then
                    7875
                  else
                    8001+127*(s-127)
        else
          if s<151 then
            if s<140 then
              if s<134 then
                if s<131 then
                  8256+129*(s-129)
                else
                  if s<132 then
                    8515
                  else
                    8646+132*(s-132)
              else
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
              if s<145 then
                if s<142 then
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
                  if s<149 then
                    10878
                  else
                    11026+149*(s-149)
          else
            if s<162 then
              if s<156 then
                if s<153 then
                  11325+151*(s-151)
                else
                  if s<154 then
                    11628
                  else
                    11781+154*(s-154)
              else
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
              if s<167 then
                if s<164 then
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
                  if s<171 then
                    14365
                  else
                    14535+171*(s-171)
    else
      if s<260 then
        if s<216 then
          if s<194 then
            if s<183 then
              if s<178 then
                if s<175 then
                  14878+1*(s-173)
                else
                  if s<176 then
                    14881
                  else
                    14884+4*(s-176)
              else
                if s<180 then
                  14893+6*(s-178)
                else
                  if s<181 then
                    14906
                  else
                    14914+9*(s-181)
            else
              if s<188 then
                if s<185 then
                  14933+11*(s-183)
                else
                  if s<186 then
                    14956
                  else
                    14969+14*(s-186)
              else
                if s<191 then
                  if s<189 then
                    14998
                  else
                    15014+17*(s-189)
                else
                  if s<192 then
                    15049
                  else
                    15068+20*(s-192)
          else
            if s<205 then
              if s<199 then
                if s<196 then
                  15109+22*(s-194)
                else
                  if s<197 then
                    15154
                  else
                    15178+25*(s-197)
              else
                if s<202 then
                  if s<200 then
                    15229
                  else
                    15256+28*(s-200)
                else
                  if s<203 then
                    15313
                  else
                    15343+31*(s-203)
            else
              if s<210 then
                if s<207 then
                  15406+33*(s-205)
                else
                  if s<208 then
                    15473
                  else
                    15508+36*(s-208)
              else
                if s<213 then
                  if s<211 then
                    15581
                  else
                    15619+39*(s-211)
                else
                  if s<214 then
                    15698
                  else
                    15739+42*(s-214)
        else
          if s<238 then
            if s<227 then
              if s<221 then
                if s<218 then
                  15824+44*(s-216)
                else
                  if s<219 then
                    15913
                  else
                    15959+47*(s-219)
              else
                if s<224 then
                  if s<222 then
                    16054
                  else
                    16103+50*(s-222)
                else
                  if s<225 then
                    16204
                  else
                    16256+53*(s-225)
            else
              if s<232 then
                if s<229 then
                  16363+55*(s-227)
                else
                  if s<230 then
                    16474
                  else
                    16531+58*(s-230)
              else
                if s<235 then
                  if s<233 then
                    16648
                  else
                    16708+61*(s-233)
                else
                  if s<236 then
                    16831
                  else
                    16894+64*(s-236)
          else
            if s<249 then
              if s<243 then
                if s<240 then
                  17023+66*(s-238)
                else
                  if s<241 then
                    17156
                  else
                    17224+69*(s-241)
              else
                if s<246 then
                  if s<244 then
                    17363
                  else
                    17434+72*(s-244)
                else
                  if s<247 then
                    17579
                  else
                    17653+75*(s-247)
            else
              if s<254 then
                if s<251 then
                  17804+77*(s-249)
                else
                  if s<252 then
                    17959
                  else
                    18038+80*(s-252)
              else
                if s<257 then
                  if s<255 then
                    18199
                  else
                    18281+83*(s-255)
                else
                  if s<258 then
                    18448
                  else
                    18533+86*(s-258)
      else
        if s<303 then
          if s<281 then
            if s<270 then
              if s<265 then
                if s<262 then
                  18706+88*(s-260)
                else
                  if s<263 then
                    18883
                  else
                    18973+91*(s-263)
              else
                if s<267 then
                  19156+93*(s-265)
                else
                  if s<268 then
                    19343
                  else
                    19438+96*(s-268)
            else
              if s<275 then
                if s<272 then
                  19631+98*(s-270)
                else
                  if s<273 then
                    19828
                  else
                    19928+101*(s-273)
              else
                if s<278 then
                  if s<276 then
                    20131
                  else
                    20234+104*(s-276)
                else
                  if s<279 then
                    20443
                  else
                    20549+107*(s-279)
          else
            if s<292 then
              if s<286 then
                if s<283 then
                  20764+109*(s-281)
                else
                  if s<284 then
                    20983
                  else
                    21094+112*(s-284)
              else
                if s<289 then
                  if s<287 then
                    21319
                  else
                    21433+115*(s-287)
                else
                  if s<290 then
                    21664
                  else
                    21781+118*(s-290)
            else
              if s<297 then
                if s<294 then
                  22018+120*(s-292)
                else
                  if s<295 then
                    22259
                  else
                    22381+123*(s-295)
              else
                if s<300 then
                  if s<298 then
                    22628
                  else
                    22753+126*(s-298)
                else
                  if s<301 then
                    23006
                  else
                    23134+129*(s-301)
        else
          if s<325 then
            if s<314 then
              if s<308 then
                if s<305 then
                  23393+131*(s-303)
                else
                  if s<306 then
                    23656
                  else
                    23789+134*(s-306)
              else
                if s<311 then
                  if s<309 then
                    24058
                  else
                    24194+137*(s-309)
                else
                  if s<312 then
                    24469
                  else
                    24608+140*(s-312)
            else
              if s<319 then
                if s<316 then
                  24889+142*(s-314)
                else
                  if s<317 then
                    25174
                  else
                    25318+145*(s-317)
              else
                if s<322 then
                  if s<320 then
                    25609
                  else
                    25756+148*(s-320)
                else
                  if s<323 then
                    26053
                  else
                    26203+151*(s-323)
          else
            if s<336 then
              if s<330 then
                if s<327 then
                  26506+153*(s-325)
                else
                  if s<328 then
                    26813
                  else
                    26968+156*(s-328)
              else
                if s<333 then
                  if s<331 then
                    27281
                  else
                    27439+159*(s-331)
                else
                  if s<334 then
                    27758
                  else
                    27919+162*(s-334)
            else
              if s<341 then
                if s<338 then
                  28244+164*(s-336)
                else
                  if s<339 then
                    28573
                  else
                    28739+167*(s-339)
              else
                if s<344 then
                  if s<342 then
                    29074
                  else
                    29243+170*(s-342)
                else
                  if s<345 then
                    29584
                  else
                    29756+173*(s-345)
  else
    if s<520 then
      if s<433 then
        if s<390 then
          if s<368 then
            if s<357 then
              if s<352 then
                if s<349 then
                  30107+92*(s-347)
                else
                  30292+93*(s-349)
              else
                30571+94*(s-352)
            else
              if s<362 then
                if s<359 then
                  31042+95*(s-357)
                else
                  if s<360 then
                    31232
                  else
                    31327+96*(s-360)
              else
                if s<365 then
                  31519+96*(s-362)
                else
                  31808+97*(s-365)
          else
            if s<379 then
              if s<373 then
                32099+98*(s-368)
              else
                if s<376 then
                  32590+99*(s-373)
                else
                  32887+100*(s-376)
            else
              if s<384 then
                if s<381 then
                  33187+100*(s-379)
                else
                  33388+101*(s-381)
              else
                if s<387 then
                  33691+102*(s-384)
                else
                  if s<388 then
                    33997
                  else
                    34099+103*(s-388)
        else
          if s<411 then
            if s<400 then
              if s<395 then
                if s<392 then
                  34305+103*(s-390)
                else
                  34511+104*(s-392)
              else
                if s<397 then
                  34823+104*(s-395)
                else
                  35032+105*(s-397)
            else
              if s<405 then
                35347+106*(s-400)
              else
                if s<408 then
                  35878+107*(s-405)
                else
                  36199+108*(s-408)
          else
            if s<422 then
              if s<416 then
                if s<413 then
                  36523+108*(s-411)
                else
                  36740+109*(s-413)
              else
                if s<419 then
                  37067+110*(s-416)
                else
                  if s<420 then
                    37397
                  else
                    37507+111*(s-420)
            else
              if s<427 then
                if s<424 then
                  37729+111*(s-422)
                else
                  37951+112*(s-424)
              else
                if s<430 then
                  if s<428 then
                    38287
                  else
                    38399+113*(s-428)
                else
                  38625+113*(s-430)
      else
        if s<476 then
          if s<454 then
            if s<443 then
              if s<438 then
                if s<435 then
                  38965+114*(s-433)
                else
                  if s<436 then
                    39193
                  else
                    39307+115*(s-436)
              else
                if s<440 then
                  39537+115*(s-438)
                else
                  39767+116*(s-440)
            else
              if s<448 then
                if s<445 then
                  40115+116*(s-443)
                else
                  40348+117*(s-445)
              else
                if s<451 then
                  40699+118*(s-448)
                else
                  if s<452 then
                    41053
                  else
                    41171+119*(s-452)
          else
            if s<465 then
              if s<459 then
                if s<456 then
                  41409+119*(s-454)
                else
                  41647+120*(s-456)
              else
                if s<462 then
                  if s<460 then
                    42007
                  else
                    42127+121*(s-460)
                else
                  42369+121*(s-462)
            else
              if s<470 then
                if s<467 then
                  42733+122*(s-465)
                else
                  if s<468 then
                    42977
                  else
                    43099+123*(s-468)
              else
                if s<473 then
                  43345+123*(s-470)
                else
                  43715+124*(s-473)
        else
          if s<498 then
            if s<487 then
              if s<481 then
                44087+125*(s-476)
              else
                if s<484 then
                  44713+126*(s-481)
                else
                  45091+127*(s-484)
            else
              if s<492 then
                if s<489 then
                  45472+127*(s-487)
                else
                  45727+128*(s-489)
              else
                if s<495 then
                  46111+129*(s-492)
                else
                  if s<496 then
                    46498
                  else
                    46627+130*(s-496)
          else
            if s<509 then
              if s<503 then
                if s<500 then
                  46887+130*(s-498)
                else
                  47147+131*(s-500)
              else
                if s<506 then
                  if s<504 then
                    47540
                  else
                    47671+132*(s-504)
                else
                  47935+132*(s-506)
            else
              if s<514 then
                if s<511 then
                  48332+133*(s-509)
                else
                  if s<512 then
                    48598
                  else
                    48731+134*(s-512)
              else
                if s<517 then
                  48999+134*(s-514)
                else
                  49402+135*(s-517)
    else
      if s<607 then
        if s<563 then
          if s<541 then
            if s<530 then
              if s<525 then
                49807+136*(s-520)
              else
                if s<527 then
                  50488+137*(s-525)
                else
                  if s<528 then
                    50762
                  else
                    50899+138*(s-528)
            else
              if s<535 then
                if s<532 then
                  51175+138*(s-530)
                else
                  51451+139*(s-532)
              else
                if s<538 then
                  if s<536 then
                    51868
                  else
                    52007+140*(s-536)
                else
                  52287+140*(s-538)
          else
            if s<552 then
              if s<546 then
                if s<543 then
                  52708+141*(s-541)
                else
                  if s<544 then
                    52990
                  else
                    53131+142*(s-544)
              else
                if s<549 then
                  53415+142*(s-546)
                else
                  53842+143*(s-549)
            else
              if s<557 then
                54271+144*(s-552)
              else
                if s<560 then
                  54992+145*(s-557)
                else
                  55427+146*(s-560)
        else
          if s<585 then
            if s<574 then
              if s<568 then
                if s<565 then
                  55865+146*(s-563)
                else
                  56158+147*(s-565)
              else
                if s<571 then
                  56599+148*(s-568)
                else
                  if s<572 then
                    57043
                  else
                    57191+149*(s-572)
            else
              if s<579 then
                if s<576 then
                  57489+149*(s-574)
                else
                  57787+150*(s-576)
              else
                if s<582 then
                  if s<580 then
                    58237
                  else
                    58387+151*(s-580)
                else
                  58689+151*(s-582)
          else
            if s<596 then
              if s<590 then
                if s<587 then
                  59143+152*(s-585)
                else
                  if s<588 then
                    59447
                  else
                    59599+153*(s-588)
              else
                if s<593 then
                  59905+153*(s-590)
                else
                  60365+154*(s-593)
            else
              if s<601 then
                60827+155*(s-596)
              else
                if s<604 then
                  61603+156*(s-601)
                else
                  62071+157*(s-604)
      else
        if s<650 then
          if s<628 then
            if s<617 then
              if s<612 then
                if s<609 then
                  62542+157*(s-607)
                else
                  62857+158*(s-609)
              else
                63331+159*(s-612)
            else
              if s<622 then
                if s<619 then
                  64127+160*(s-617)
                else
                  if s<620 then
                    64447
                  else
                    64607+161*(s-620)
              else
                if s<625 then
                  if s<623 then
                    64929
                  else
                    65090+167*(s-623)
                else
                  if s<626 then
                    65434
                  else
                    65610+177*(s-626)
          else
            if s<639 then
              if s<633 then
                if s<630 then
                  65964+177*(s-628)
                else
                  66319+178*(s-630)
              else
                if s<636 then
                  if s<634 then
                    66853
                  else
                    67031+179*(s-634)
                else
                  67389+179*(s-636)
            else
              if s<644 then
                67927+180*(s-639)
              else
                if s<647 then
                  68828+181*(s-644)
                else
                  if s<648 then
                    69372
                  else
                    69553+182*(s-648)
        else
          if s<672 then
            if s<661 then
              if s<655 then
                if s<652 then
                  69917+182*(s-650)
                else
                  70282+183*(s-652)
              else
                if s<658 then
                  if s<656 then
                    70831
                  else
                    71014+184*(s-656)
                else
                  if s<659 then
                    71382
                  else
                    71566+185*(s-659)
            else
              if s<666 then
                if s<663 then
                  71935+185*(s-661)
                else
                  if s<664 then
                    72305
                  else
                    72490+186*(s-664)
              else
                if s<669 then
                  72862+186*(s-666)
                else
                  73420+187*(s-669)
          else
            if s<683 then
              if s<677 then
                if s<674 then
                  73981+188*(s-672)
                else
                  74356+188*(s-674)
              else
                74920+189*(s-677)
            else
              if s<688 then
                if s<685 then
                  76055+190*(s-683)
                else
                  if s<686 then
                    76435
                  else
                    76625+191*(s-686)
              else
                if s<691 then
                  77007+191*(s-688)
                else
                  if s<692 then
                    77581
                  else
                    77772+192*(s-692)

private theorem slice_0 :
    FiniteBooleanRows.slice 694 32 (row 87 values) 0=true := by decide +kernel

private theorem slice_1 :
    FiniteBooleanRows.slice 694 32 (row 87 values) 1=true := by decide +kernel

private theorem slice_2 :
    FiniteBooleanRows.slice 694 32 (row 87 values) 2=true := by decide +kernel

private theorem slice_3 :
    FiniteBooleanRows.slice 694 32 (row 87 values) 3=true := by decide +kernel

private theorem slice_4 :
    FiniteBooleanRows.slice 694 32 (row 87 values) 4=true := by decide +kernel

private theorem slice_5 :
    FiniteBooleanRows.slice 694 32 (row 87 values) 5=true := by decide +kernel

private theorem slice_6 :
    FiniteBooleanRows.slice 694 32 (row 87 values) 6=true := by decide +kernel

private theorem slice_7 :
    FiniteBooleanRows.slice 694 32 (row 87 values) 7=true := by decide +kernel

private theorem slice_8 :
    FiniteBooleanRows.slice 694 32 (row 87 values) 8=true := by decide +kernel

private theorem slice_9 :
    FiniteBooleanRows.slice 694 32 (row 87 values) 9=true := by decide +kernel

private theorem slice_10 :
    FiniteBooleanRows.slice 694 32 (row 87 values) 10=true := by decide +kernel

private theorem slice_11 :
    FiniteBooleanRows.slice 694 32 (row 87 values) 11=true := by decide +kernel

private theorem slice_12 :
    FiniteBooleanRows.slice 694 32 (row 87 values) 12=true := by decide +kernel

private theorem slice_13 :
    FiniteBooleanRows.slice 694 32 (row 87 values) 13=true := by decide +kernel

private theorem slice_14 :
    FiniteBooleanRows.slice 694 32 (row 87 values) 14=true := by decide +kernel

private theorem slice_15 :
    FiniteBooleanRows.slice 694 32 (row 87 values) 15=true := by decide +kernel

private theorem slice_16 :
    FiniteBooleanRows.slice 694 32 (row 87 values) 16=true := by decide +kernel

private theorem slice_17 :
    FiniteBooleanRows.slice 694 32 (row 87 values) 17=true := by decide +kernel

private theorem slice_18 :
    FiniteBooleanRows.slice 694 32 (row 87 values) 18=true := by decide +kernel

private theorem slice_19 :
    FiniteBooleanRows.slice 694 32 (row 87 values) 19=true := by decide +kernel

private theorem slice_20 :
    FiniteBooleanRows.slice 694 32 (row 87 values) 20=true := by decide +kernel

private theorem slice_21 :
    FiniteBooleanRows.slice 694 32 (row 87 values) 21=true := by decide +kernel

private theorem rows : (List.range (order 87+1)).all (row 87 values)=true := by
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

theorem profile : Nonempty (Profile 87) :=
  profile_from_rows 87 values rows (by decide +kernel)

#print axioms profile

end Erdos556External.Even47ProfileData87
