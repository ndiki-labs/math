module
import all Erdos556External.Even47ProfileWitness
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini. Private profile certificate for the half-length 90. -/
namespace Erdos556External.Even47ProfileData90

open Erdos556External.Even47Numerics
open Erdos556External.Even47ProfileWitness
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def values (s : Nat) : Nat :=
  if s<359 then
    if s<179 then
      if s<89 then
        if s<44 then
          if s<22 then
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
              if s<16 then
                if s<13 then
                  55+11*(s-11)
                else
                  if s<14 then
                    78
                  else
                    91+14*(s-14)
              else
                if s<19 then
                  if s<17 then
                    120
                  else
                    136+17*(s-17)
                else
                  if s<20 then
                    171
                  else
                    190+20*(s-20)
          else
            if s<33 then
              if s<27 then
                if s<24 then
                  231+22*(s-22)
                else
                  if s<25 then
                    276
                  else
                    300+25*(s-25)
              else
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
              if s<38 then
                if s<35 then
                  528+33*(s-33)
                else
                  if s<36 then
                    595
                  else
                    630+36*(s-36)
              else
                if s<41 then
                  if s<39 then
                    703
                  else
                    741+39*(s-39)
                else
                  if s<42 then
                    820
                  else
                    861+42*(s-42)
        else
          if s<66 then
            if s<55 then
              if s<49 then
                if s<46 then
                  946+44*(s-44)
                else
                  if s<47 then
                    1035
                  else
                    1081+47*(s-47)
              else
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
              if s<60 then
                if s<57 then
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
                  if s<64 then
                    1953
                  else
                    2016+64*(s-64)
          else
            if s<77 then
              if s<71 then
                if s<68 then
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
                  if s<75 then
                    2701
                  else
                    2775+75*(s-75)
            else
              if s<83 then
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
        if s<134 then
          if s<111 then
            if s<100 then
              if s<94 then
                if s<91 then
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
                  if s<98 then
                    4656
                  else
                    4753+98*(s-98)
            else
              if s<105 then
                if s<102 then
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
            if s<122 then
              if s<116 then
                if s<113 then
                  6105+111*(s-111)
                else
                  if s<114 then
                    6328
                  else
                    6441+114*(s-114)
              else
                if s<119 then
                  if s<117 then
                    6670
                  else
                    6786+117*(s-117)
                else
                  if s<120 then
                    7021
                  else
                    7140+120*(s-120)
            else
              if s<128 then
                if s<125 then
                  if s<123 then
                    7381
                  else
                    7503+123*(s-123)
                else
                  if s<126 then
                    7750
                  else
                    7875+126*(s-126)
              else
                if s<131 then
                  if s<129 then
                    8128
                  else
                    8256+129*(s-129)
                else
                  if s<132 then
                    8515
                  else
                    8646+132*(s-132)
        else
          if s<156 then
            if s<145 then
              if s<139 then
                if s<136 then
                  8911+134*(s-134)
                else
                  if s<137 then
                    9180
                  else
                    9316+137*(s-137)
              else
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
              if s<150 then
                if s<147 then
                  10440+145*(s-145)
                else
                  if s<148 then
                    10731
                  else
                    10878+148*(s-148)
              else
                if s<153 then
                  if s<151 then
                    11175
                  else
                    11325+151*(s-151)
                else
                  if s<154 then
                    11628
                  else
                    11781+154*(s-154)
          else
            if s<167 then
              if s<161 then
                if s<158 then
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
      if s<269 then
        if s<224 then
          if s<201 then
            if s<190 then
              if s<184 then
                if s<181 then
                  15931+1*(s-179)
                else
                  if s<182 then
                    15934
                  else
                    15937+4*(s-182)
              else
                if s<187 then
                  if s<185 then
                    15946
                  else
                    15952+7*(s-185)
                else
                  if s<188 then
                    15967
                  else
                    15976+10*(s-188)
            else
              if s<195 then
                if s<192 then
                  15997+12*(s-190)
                else
                  if s<193 then
                    16022
                  else
                    16036+15*(s-193)
              else
                if s<198 then
                  if s<196 then
                    16067
                  else
                    16084+18*(s-196)
                else
                  if s<199 then
                    16121
                  else
                    16141+21*(s-199)
          else
            if s<212 then
              if s<206 then
                if s<203 then
                  16184+23*(s-201)
                else
                  if s<204 then
                    16231
                  else
                    16256+26*(s-204)
              else
                if s<209 then
                  if s<207 then
                    16309
                  else
                    16337+29*(s-207)
                else
                  if s<210 then
                    16396
                  else
                    16427+32*(s-210)
            else
              if s<218 then
                if s<215 then
                  if s<213 then
                    16492
                  else
                    16526+35*(s-213)
                else
                  if s<216 then
                    16597
                  else
                    16634+38*(s-216)
              else
                if s<221 then
                  if s<219 then
                    16711
                  else
                    16751+41*(s-219)
                else
                  if s<222 then
                    16834
                  else
                    16877+44*(s-222)
        else
          if s<246 then
            if s<235 then
              if s<229 then
                if s<226 then
                  16966+46*(s-224)
                else
                  if s<227 then
                    17059
                  else
                    17107+49*(s-227)
              else
                if s<232 then
                  if s<230 then
                    17206
                  else
                    17257+52*(s-230)
                else
                  if s<233 then
                    17362
                  else
                    17416+55*(s-233)
            else
              if s<240 then
                if s<237 then
                  17527+57*(s-235)
                else
                  if s<238 then
                    17642
                  else
                    17701+60*(s-238)
              else
                if s<243 then
                  if s<241 then
                    17822
                  else
                    17884+63*(s-241)
                else
                  if s<244 then
                    18011
                  else
                    18076+66*(s-244)
          else
            if s<257 then
              if s<251 then
                if s<248 then
                  18209+68*(s-246)
                else
                  if s<249 then
                    18346
                  else
                    18416+71*(s-249)
              else
                if s<254 then
                  if s<252 then
                    18559
                  else
                    18632+74*(s-252)
                else
                  if s<255 then
                    18781
                  else
                    18857+77*(s-255)
            else
              if s<263 then
                if s<260 then
                  if s<258 then
                    19012
                  else
                    19091+80*(s-258)
                else
                  if s<261 then
                    19252
                  else
                    19334+83*(s-261)
              else
                if s<266 then
                  if s<264 then
                    19501
                  else
                    19586+86*(s-264)
                else
                  if s<267 then
                    19759
                  else
                    19847+89*(s-267)
      else
        if s<314 then
          if s<291 then
            if s<280 then
              if s<274 then
                if s<271 then
                  20026+91*(s-269)
                else
                  if s<272 then
                    20209
                  else
                    20302+94*(s-272)
              else
                if s<277 then
                  if s<275 then
                    20491
                  else
                    20587+97*(s-275)
                else
                  if s<278 then
                    20782
                  else
                    20881+100*(s-278)
            else
              if s<285 then
                if s<282 then
                  21082+102*(s-280)
                else
                  if s<283 then
                    21287
                  else
                    21391+105*(s-283)
              else
                if s<288 then
                  if s<286 then
                    21602
                  else
                    21709+108*(s-286)
                else
                  if s<289 then
                    21926
                  else
                    22036+111*(s-289)
          else
            if s<302 then
              if s<296 then
                if s<293 then
                  22259+113*(s-291)
                else
                  if s<294 then
                    22486
                  else
                    22601+116*(s-294)
              else
                if s<299 then
                  if s<297 then
                    22834
                  else
                    22952+119*(s-297)
                else
                  if s<300 then
                    23191
                  else
                    23312+122*(s-300)
            else
              if s<308 then
                if s<305 then
                  if s<303 then
                    23557
                  else
                    23681+125*(s-303)
                else
                  if s<306 then
                    23932
                  else
                    24059+128*(s-306)
              else
                if s<311 then
                  if s<309 then
                    24316
                  else
                    24446+131*(s-309)
                else
                  if s<312 then
                    24709
                  else
                    24842+134*(s-312)
        else
          if s<336 then
            if s<325 then
              if s<319 then
                if s<316 then
                  25111+136*(s-314)
                else
                  if s<317 then
                    25384
                  else
                    25522+139*(s-317)
              else
                if s<322 then
                  if s<320 then
                    25801
                  else
                    25942+142*(s-320)
                else
                  if s<323 then
                    26227
                  else
                    26371+145*(s-323)
            else
              if s<330 then
                if s<327 then
                  26662+147*(s-325)
                else
                  if s<328 then
                    26957
                  else
                    27106+150*(s-328)
              else
                if s<333 then
                  if s<331 then
                    27407
                  else
                    27559+153*(s-331)
                else
                  if s<334 then
                    27866
                  else
                    28021+156*(s-334)
          else
            if s<347 then
              if s<341 then
                if s<338 then
                  28334+158*(s-336)
                else
                  if s<339 then
                    28651
                  else
                    28811+161*(s-339)
              else
                if s<344 then
                  if s<342 then
                    29134
                  else
                    29297+164*(s-342)
                else
                  if s<345 then
                    29626
                  else
                    29792+167*(s-345)
            else
              if s<353 then
                if s<350 then
                  if s<348 then
                    30127
                  else
                    30296+170*(s-348)
                else
                  if s<351 then
                    30637
                  else
                    30809+173*(s-351)
              else
                if s<356 then
                  if s<354 then
                    31156
                  else
                    31331+176*(s-354)
                else
                  if s<357 then
                    31684
                  else
                    31862+179*(s-357)
  else
    if s<538 then
      if s<448 then
        if s<403 then
          if s<381 then
            if s<370 then
              if s<364 then
                if s<361 then
                  32213+95*(s-359)
                else
                  32404+96*(s-361)
              else
                if s<367 then
                  32692+97*(s-364)
                else
                  if s<368 then
                    32983
                  else
                    33080+98*(s-368)
            else
              if s<375 then
                if s<372 then
                  33276+98*(s-370)
                else
                  33472+99*(s-372)
              else
                if s<378 then
                  if s<376 then
                    33769
                  else
                    33868+100*(s-376)
                else
                  34068+100*(s-378)
          else
            if s<392 then
              if s<386 then
                if s<383 then
                  34369+101*(s-381)
                else
                  if s<384 then
                    34571
                  else
                    34672+102*(s-384)
              else
                if s<389 then
                  34876+102*(s-386)
                else
                  35183+103*(s-389)
            else
              if s<397 then
                35492+104*(s-392)
              else
                if s<400 then
                  36013+105*(s-397)
                else
                  36328+106*(s-400)
        else
          if s<425 then
            if s<414 then
              if s<408 then
                if s<405 then
                  36646+106*(s-403)
                else
                  36859+107*(s-405)
              else
                if s<411 then
                  37180+108*(s-408)
                else
                  if s<412 then
                    37504
                  else
                    37612+109*(s-412)
            else
              if s<419 then
                if s<416 then
                  37830+109*(s-414)
                else
                  38048+110*(s-416)
              else
                if s<422 then
                  if s<420 then
                    38378
                  else
                    38488+111*(s-420)
                else
                  38710+111*(s-422)
          else
            if s<436 then
              if s<430 then
                if s<427 then
                  39044+112*(s-425)
                else
                  if s<428 then
                    39268
                  else
                    39380+113*(s-428)
              else
                if s<433 then
                  39606+113*(s-430)
                else
                  39946+114*(s-433)
            else
              if s<442 then
                if s<439 then
                  40288+115*(s-436)
                else
                  if s<440 then
                    40633
                  else
                    40748+116*(s-440)
              else
                if s<445 then
                  40980+116*(s-442)
                else
                  41329+117*(s-445)
      else
        if s<493 then
          if s<470 then
            if s<459 then
              if s<453 then
                41680+118*(s-448)
              else
                if s<456 then
                  42271+119*(s-453)
                else
                  42628+120*(s-456)
            else
              if s<464 then
                if s<461 then
                  42988+120*(s-459)
                else
                  43229+121*(s-461)
              else
                if s<467 then
                  43592+122*(s-464)
                else
                  if s<468 then
                    43958
                  else
                    44080+123*(s-468)
          else
            if s<481 then
              if s<475 then
                if s<472 then
                  44326+123*(s-470)
                else
                  44572+124*(s-472)
              else
                if s<478 then
                  if s<476 then
                    44944
                  else
                    45068+125*(s-476)
                else
                  45318+125*(s-478)
            else
              if s<487 then
                if s<484 then
                  45694+126*(s-481)
                else
                  46072+127*(s-484)
              else
                if s<490 then
                  if s<488 then
                    46453
                  else
                    46580+128*(s-488)
                else
                  46836+128*(s-490)
        else
          if s<515 then
            if s<504 then
              if s<498 then
                if s<495 then
                  47221+129*(s-493)
                else
                  if s<496 then
                    47479
                  else
                    47608+130*(s-496)
              else
                if s<501 then
                  47868+130*(s-498)
                else
                  48259+131*(s-501)
            else
              if s<509 then
                48652+132*(s-504)
              else
                if s<512 then
                  49313+133*(s-509)
                else
                  49712+134*(s-512)
          else
            if s<526 then
              if s<520 then
                if s<517 then
                  50114+134*(s-515)
                else
                  50383+135*(s-517)
              else
                if s<523 then
                  50788+136*(s-520)
                else
                  if s<524 then
                    51196
                  else
                    51332+137*(s-524)
            else
              if s<532 then
                if s<529 then
                  51606+137*(s-526)
                else
                  52018+138*(s-529)
              else
                if s<535 then
                  52432+139*(s-532)
                else
                  if s<536 then
                    52849
                  else
                    52988+140*(s-536)
    else
      if s<628 then
        if s<583 then
          if s<560 then
            if s<549 then
              if s<543 then
                if s<540 then
                  53268+140*(s-538)
                else
                  53548+141*(s-540)
              else
                if s<546 then
                  if s<544 then
                    53971
                  else
                    54112+142*(s-544)
                else
                  54396+142*(s-546)
            else
              if s<554 then
                if s<551 then
                  54823+143*(s-549)
                else
                  if s<552 then
                    55109
                  else
                    55252+144*(s-552)
              else
                if s<557 then
                  55540+144*(s-554)
                else
                  55973+145*(s-557)
          else
            if s<571 then
              if s<565 then
                56408+146*(s-560)
              else
                if s<568 then
                  57139+147*(s-565)
                else
                  57580+148*(s-568)
            else
              if s<577 then
                if s<574 then
                  if s<572 then
                    58024
                  else
                    58172+149*(s-572)
                else
                  58470+149*(s-574)
              else
                if s<580 then
                  58918+150*(s-577)
                else
                  59368+151*(s-580)
        else
          if s<605 then
            if s<594 then
              if s<588 then
                if s<585 then
                  59821+151*(s-583)
                else
                  60124+152*(s-585)
              else
                if s<591 then
                  60580+153*(s-588)
                else
                  if s<592 then
                    61039
                  else
                    61192+154*(s-592)
            else
              if s<599 then
                if s<596 then
                  61500+154*(s-594)
                else
                  61808+155*(s-596)
              else
                if s<602 then
                  if s<600 then
                    62273
                  else
                    62428+156*(s-600)
                else
                  62740+156*(s-602)
          else
            if s<616 then
              if s<610 then
                if s<607 then
                  63209+157*(s-605)
                else
                  if s<608 then
                    63523
                  else
                    63680+158*(s-608)
              else
                if s<613 then
                  63996+158*(s-610)
                else
                  64471+159*(s-613)
            else
              if s<622 then
                if s<619 then
                  64948+160*(s-616)
                else
                  if s<620 then
                    65428
                  else
                    65588+161*(s-620)
              else
                if s<625 then
                  65910+161*(s-622)
                else
                  66394+162*(s-625)
      else
        if s<673 then
          if s<650 then
            if s<639 then
              if s<633 then
                66880+163*(s-628)
              else
                if s<636 then
                  67696+164*(s-633)
                else
                  68188+165*(s-636)
            else
              if s<644 then
                if s<641 then
                  68683+165*(s-639)
                else
                  if s<642 then
                    69021
                  else
                    69202+182*(s-642)
              else
                if s<647 then
                  if s<645 then
                    69565
                  else
                    69748+182*(s-645)
                else
                  70112+183*(s-647)
          else
            if s<661 then
              if s<655 then
                if s<652 then
                  70661+184*(s-650)
                else
                  if s<653 then
                    71029
                  else
                    71212+185*(s-653)
              else
                if s<658 then
                  if s<656 then
                    71581
                  else
                    71766+184*(s-656)
                else
                  if s<659 then
                    72135
                  else
                    72321+185*(s-659)
            else
              if s<667 then
                if s<664 then
                  72692+186*(s-661)
                else
                  if s<665 then
                    73251
                  else
                    73437+187*(s-665)
              else
                if s<670 then
                  if s<668 then
                    73811
                  else
                    73999+187*(s-668)
                else
                  74374+188*(s-670)
        else
          if s<695 then
            if s<684 then
              if s<678 then
                74939+189*(s-673)
              else
                if s<681 then
                  75885+190*(s-678)
                else
                  76455+191*(s-681)
            else
              if s<689 then
                if s<686 then
                  77028+191*(s-684)
                else
                  77410+192*(s-686)
              else
                if s<692 then
                  if s<690 then
                    77986
                  else
                    78179+192*(s-690)
                else
                  if s<693 then
                    78564
                  else
                    78757+194*(s-693)
          else
            if s<706 then
              if s<700 then
                if s<697 then
                  79144+194*(s-695)
                else
                  if s<698 then
                    79532
                  else
                    79726+195*(s-698)
              else
                if s<703 then
                  if s<701 then
                    80115
                  else
                    80310+196*(s-701)
                else
                  if s<704 then
                    80701
                  else
                    80897+195*(s-704)
            else
              if s<712 then
                if s<709 then
                  if s<707 then
                    81288
                  else
                    81485+196*(s-707)
                else
                  81878+197*(s-709)
              else
                if s<715 then
                  if s<713 then
                    82470
                  else
                    82667+198*(s-713)
                else
                  if s<716 then
                    83064
                  else
                    83262+199*(s-716)

private theorem slice_0 :
    FiniteBooleanRows.slice 718 32 (row 90 values) 0=true := by decide +kernel

private theorem slice_1 :
    FiniteBooleanRows.slice 718 32 (row 90 values) 1=true := by decide +kernel

private theorem slice_2 :
    FiniteBooleanRows.slice 718 32 (row 90 values) 2=true := by decide +kernel

private theorem slice_3 :
    FiniteBooleanRows.slice 718 32 (row 90 values) 3=true := by decide +kernel

private theorem slice_4 :
    FiniteBooleanRows.slice 718 32 (row 90 values) 4=true := by decide +kernel

private theorem slice_5 :
    FiniteBooleanRows.slice 718 32 (row 90 values) 5=true := by decide +kernel

private theorem slice_6 :
    FiniteBooleanRows.slice 718 32 (row 90 values) 6=true := by decide +kernel

private theorem slice_7 :
    FiniteBooleanRows.slice 718 32 (row 90 values) 7=true := by decide +kernel

private theorem slice_8 :
    FiniteBooleanRows.slice 718 32 (row 90 values) 8=true := by decide +kernel

private theorem slice_9 :
    FiniteBooleanRows.slice 718 32 (row 90 values) 9=true := by decide +kernel

private theorem slice_10 :
    FiniteBooleanRows.slice 718 32 (row 90 values) 10=true := by decide +kernel

private theorem slice_11 :
    FiniteBooleanRows.slice 718 32 (row 90 values) 11=true := by decide +kernel

private theorem slice_12 :
    FiniteBooleanRows.slice 718 32 (row 90 values) 12=true := by decide +kernel

private theorem slice_13 :
    FiniteBooleanRows.slice 718 32 (row 90 values) 13=true := by decide +kernel

private theorem slice_14 :
    FiniteBooleanRows.slice 718 32 (row 90 values) 14=true := by decide +kernel

private theorem slice_15 :
    FiniteBooleanRows.slice 718 32 (row 90 values) 15=true := by decide +kernel

private theorem slice_16 :
    FiniteBooleanRows.slice 718 32 (row 90 values) 16=true := by decide +kernel

private theorem slice_17 :
    FiniteBooleanRows.slice 718 32 (row 90 values) 17=true := by decide +kernel

private theorem slice_18 :
    FiniteBooleanRows.slice 718 32 (row 90 values) 18=true := by decide +kernel

private theorem slice_19 :
    FiniteBooleanRows.slice 718 32 (row 90 values) 19=true := by decide +kernel

private theorem slice_20 :
    FiniteBooleanRows.slice 718 32 (row 90 values) 20=true := by decide +kernel

private theorem slice_21 :
    FiniteBooleanRows.slice 718 32 (row 90 values) 21=true := by decide +kernel

private theorem slice_22 :
    FiniteBooleanRows.slice 718 32 (row 90 values) 22=true := by decide +kernel

private theorem rows : (List.range (order 90+1)).all (row 90 values)=true := by
  apply FiniteBooleanRows.of_slices (width := 32) (by decide)
  intro i within
  change i<23 at within
  have possible : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14
    ∨ i=15 ∨ i=16 ∨ i=17 ∨ i=18 ∨ i=19 ∨ i=20 ∨ i=21 ∨ i=22 := by omega
  rcases possible with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

theorem profile : Nonempty (Profile 90) :=
  profile_from_rows 90 values rows (by decide +kernel)

#print axioms profile

end Erdos556External.Even47ProfileData90
