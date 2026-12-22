module
import all Erdos556External.Even47ProfileWitness
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini. Private profile certificate for the half-length 97. -/
namespace Erdos556External.Even47ProfileData97

open Erdos556External.Even47Numerics
open Erdos556External.Even47ProfileWitness
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def values (s : Nat) : Nat :=
  if s<387 then
    if s<193 then
      if s<96 then
        if s<48 then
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
                  if s<46 then
                    990
                  else
                    1035+46*(s-46)
        else
          if s<72 then
            if s<60 then
              if s<54 then
                if s<51 then
                  if s<49 then
                    1128
                  else
                    1176+49*(s-49)
                else
                  if s<52 then
                    1275
                  else
                    1326+52*(s-52)
              else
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
              if s<66 then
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
                if s<69 then
                  if s<67 then
                    2145
                  else
                    2211+67*(s-67)
                else
                  if s<70 then
                    2346
                  else
                    2415+70*(s-70)
          else
            if s<84 then
              if s<78 then
                if s<75 then
                  if s<73 then
                    2556
                  else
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
              if s<90 then
                if s<87 then
                  if s<85 then
                    3486
                  else
                    3570+85*(s-85)
                else
                  if s<88 then
                    3741
                  else
                    3828+88*(s-88)
              else
                if s<93 then
                  if s<91 then
                    4005
                  else
                    4095+91*(s-91)
                else
                  if s<94 then
                    4278
                  else
                    4371+94*(s-94)
      else
        if s<144 then
          if s<120 then
            if s<108 then
              if s<102 then
                if s<99 then
                  if s<97 then
                    4560
                  else
                    4656+97*(s-97)
                else
                  if s<100 then
                    4851
                  else
                    4950+100*(s-100)
              else
                if s<105 then
                  if s<103 then
                    5151
                  else
                    5253+103*(s-103)
                else
                  if s<106 then
                    5460
                  else
                    5565+106*(s-106)
            else
              if s<114 then
                if s<111 then
                  if s<109 then
                    5778
                  else
                    5886+109*(s-109)
                else
                  if s<112 then
                    6105
                  else
                    6216+112*(s-112)
              else
                if s<117 then
                  if s<115 then
                    6441
                  else
                    6555+115*(s-115)
                else
                  if s<118 then
                    6786
                  else
                    6903+118*(s-118)
          else
            if s<132 then
              if s<126 then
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
              if s<138 then
                if s<135 then
                  if s<133 then
                    8646
                  else
                    8778+133*(s-133)
                else
                  if s<136 then
                    9045
                  else
                    9180+136*(s-136)
              else
                if s<141 then
                  if s<139 then
                    9453
                  else
                    9591+139*(s-139)
                else
                  if s<142 then
                    9870
                  else
                    10011+142*(s-142)
        else
          if s<168 then
            if s<156 then
              if s<150 then
                if s<147 then
                  if s<145 then
                    10296
                  else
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
                  if s<166 then
                    13530
                  else
                    13695+166*(s-166)
          else
            if s<180 then
              if s<174 then
                if s<171 then
                  if s<169 then
                    14028
                  else
                    14196+169*(s-169)
                else
                  if s<172 then
                    14535
                  else
                    14706+172*(s-172)
              else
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
              if s<186 then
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
                if s<189 then
                  if s<187 then
                    17205
                  else
                    17391+187*(s-187)
                else
                  if s<191 then
                    17766+189*(s-189)
                  else
                    18145+191*(s-191)
    else
      if s<290 then
        if s<241 then
          if s<217 then
            if s<205 then
              if s<199 then
                if s<196 then
                  if s<194 then
                    18528
                  else
                    18529+2*(s-194)
                else
                  if s<197 then
                    18534
                  else
                    18538+5*(s-197)
              else
                if s<202 then
                  if s<200 then
                    18549
                  else
                    18556+8*(s-200)
                else
                  if s<203 then
                    18573
                  else
                    18583+11*(s-203)
            else
              if s<211 then
                if s<208 then
                  if s<206 then
                    18606
                  else
                    18619+14*(s-206)
                else
                  if s<209 then
                    18648
                  else
                    18664+17*(s-209)
              else
                if s<214 then
                  if s<212 then
                    18699
                  else
                    18718+20*(s-212)
                else
                  if s<215 then
                    18759
                  else
                    18781+23*(s-215)
          else
            if s<229 then
              if s<223 then
                if s<220 then
                  if s<218 then
                    18828
                  else
                    18853+26*(s-218)
                else
                  if s<221 then
                    18906
                  else
                    18934+29*(s-221)
              else
                if s<226 then
                  if s<224 then
                    18993
                  else
                    19024+32*(s-224)
                else
                  if s<227 then
                    19089
                  else
                    19123+35*(s-227)
            else
              if s<235 then
                if s<232 then
                  if s<230 then
                    19194
                  else
                    19231+38*(s-230)
                else
                  if s<233 then
                    19308
                  else
                    19348+41*(s-233)
              else
                if s<238 then
                  if s<236 then
                    19431
                  else
                    19474+44*(s-236)
                else
                  if s<239 then
                    19563
                  else
                    19609+47*(s-239)
        else
          if s<265 then
            if s<253 then
              if s<247 then
                if s<244 then
                  if s<242 then
                    19704
                  else
                    19753+50*(s-242)
                else
                  if s<245 then
                    19854
                  else
                    19906+53*(s-245)
              else
                if s<250 then
                  if s<248 then
                    20013
                  else
                    20068+56*(s-248)
                else
                  if s<251 then
                    20181
                  else
                    20239+59*(s-251)
            else
              if s<259 then
                if s<256 then
                  if s<254 then
                    20358
                  else
                    20419+62*(s-254)
                else
                  if s<257 then
                    20544
                  else
                    20608+65*(s-257)
              else
                if s<262 then
                  if s<260 then
                    20739
                  else
                    20806+68*(s-260)
                else
                  if s<263 then
                    20943
                  else
                    21013+71*(s-263)
          else
            if s<277 then
              if s<271 then
                if s<268 then
                  if s<266 then
                    21156
                  else
                    21229+74*(s-266)
                else
                  if s<269 then
                    21378
                  else
                    21454+77*(s-269)
              else
                if s<274 then
                  if s<272 then
                    21609
                  else
                    21688+80*(s-272)
                else
                  if s<275 then
                    21849
                  else
                    21931+83*(s-275)
            else
              if s<283 then
                if s<280 then
                  if s<278 then
                    22098
                  else
                    22183+86*(s-278)
                else
                  if s<281 then
                    22356
                  else
                    22444+89*(s-281)
              else
                if s<286 then
                  if s<284 then
                    22623
                  else
                    22714+92*(s-284)
                else
                  if s<288 then
                    22899+94*(s-286)
                  else
                    23088+96*(s-288)
      else
        if s<338 then
          if s<314 then
            if s<302 then
              if s<296 then
                if s<293 then
                  if s<291 then
                    23281
                  else
                    23379+99*(s-291)
                else
                  if s<294 then
                    23578
                  else
                    23679+102*(s-294)
              else
                if s<299 then
                  if s<297 then
                    23884
                  else
                    23988+105*(s-297)
                else
                  if s<300 then
                    24199
                  else
                    24306+108*(s-300)
            else
              if s<308 then
                if s<305 then
                  if s<303 then
                    24523
                  else
                    24633+111*(s-303)
                else
                  if s<306 then
                    24856
                  else
                    24969+114*(s-306)
              else
                if s<311 then
                  if s<309 then
                    25198
                  else
                    25314+117*(s-309)
                else
                  if s<312 then
                    25549
                  else
                    25668+120*(s-312)
          else
            if s<326 then
              if s<320 then
                if s<317 then
                  if s<315 then
                    25909
                  else
                    26031+123*(s-315)
                else
                  if s<318 then
                    26278
                  else
                    26403+126*(s-318)
              else
                if s<323 then
                  if s<321 then
                    26656
                  else
                    26784+129*(s-321)
                else
                  if s<324 then
                    27043
                  else
                    27174+132*(s-324)
            else
              if s<332 then
                if s<329 then
                  if s<327 then
                    27439
                  else
                    27573+135*(s-327)
                else
                  if s<330 then
                    27844
                  else
                    27981+138*(s-330)
              else
                if s<335 then
                  if s<333 then
                    28258
                  else
                    28398+141*(s-333)
                else
                  if s<336 then
                    28681
                  else
                    28824+144*(s-336)
        else
          if s<362 then
            if s<350 then
              if s<344 then
                if s<341 then
                  if s<339 then
                    29113
                  else
                    29259+147*(s-339)
                else
                  if s<342 then
                    29554
                  else
                    29703+150*(s-342)
              else
                if s<347 then
                  if s<345 then
                    30004
                  else
                    30156+153*(s-345)
                else
                  if s<348 then
                    30463
                  else
                    30618+156*(s-348)
            else
              if s<356 then
                if s<353 then
                  if s<351 then
                    30931
                  else
                    31089+159*(s-351)
                else
                  if s<354 then
                    31408
                  else
                    31569+162*(s-354)
              else
                if s<359 then
                  if s<357 then
                    31894
                  else
                    32058+165*(s-357)
                else
                  if s<360 then
                    32389
                  else
                    32556+168*(s-360)
          else
            if s<374 then
              if s<368 then
                if s<365 then
                  if s<363 then
                    32893
                  else
                    33063+171*(s-363)
                else
                  if s<366 then
                    33406
                  else
                    33579+174*(s-366)
              else
                if s<371 then
                  if s<369 then
                    33928
                  else
                    34104+177*(s-369)
                else
                  if s<372 then
                    34459
                  else
                    34638+180*(s-372)
            else
              if s<380 then
                if s<377 then
                  if s<375 then
                    34999
                  else
                    35181+183*(s-375)
                else
                  if s<378 then
                    35548
                  else
                    35733+186*(s-378)
              else
                if s<383 then
                  if s<381 then
                    36106
                  else
                    36294+189*(s-381)
                else
                  if s<385 then
                    36673+191*(s-383)
                  else
                    37056+193*(s-385)
  else
    if s<580 then
      if s<483 then
        if s<435 then
          if s<411 then
            if s<399 then
              if s<393 then
                if s<390 then
                  if s<388 then
                    37407
                  else
                    37509+103*(s-388)
                else
                  37715+103*(s-390)
              else
                if s<396 then
                  38025+104*(s-393)
                else
                  38337+105*(s-396)
            else
              if s<405 then
                if s<402 then
                  if s<400 then
                    38652
                  else
                    38757+106*(s-400)
                else
                  38969+106*(s-402)
              else
                if s<408 then
                  39288+107*(s-405)
                else
                  39609+108*(s-408)
          else
            if s<423 then
              if s<417 then
                if s<414 then
                  if s<412 then
                    39933
                  else
                    40041+109*(s-412)
                else
                  40259+109*(s-414)
              else
                if s<420 then
                  40587+110*(s-417)
                else
                  40917+111*(s-420)
            else
              if s<429 then
                if s<426 then
                  if s<424 then
                    41250
                  else
                    41361+112*(s-424)
                else
                  41585+112*(s-426)
              else
                if s<432 then
                  41922+113*(s-429)
                else
                  42261+114*(s-432)
        else
          if s<459 then
            if s<447 then
              if s<441 then
                if s<438 then
                  if s<436 then
                    42603
                  else
                    42717+115*(s-436)
                else
                  42947+115*(s-438)
              else
                if s<444 then
                  43293+116*(s-441)
                else
                  43641+117*(s-444)
            else
              if s<453 then
                if s<450 then
                  if s<448 then
                    43992
                  else
                    44109+118*(s-448)
                else
                  44345+118*(s-450)
              else
                if s<456 then
                  44700+119*(s-453)
                else
                  45057+120*(s-456)
          else
            if s<471 then
              if s<465 then
                if s<462 then
                  if s<460 then
                    45417
                  else
                    45537+121*(s-460)
                else
                  45779+121*(s-462)
              else
                if s<468 then
                  46143+122*(s-465)
                else
                  46509+123*(s-468)
            else
              if s<477 then
                if s<474 then
                  if s<472 then
                    46878
                  else
                    47001+124*(s-472)
                else
                  47249+124*(s-474)
              else
                if s<480 then
                  47622+125*(s-477)
                else
                  47997+126*(s-480)
      else
        if s<531 then
          if s<507 then
            if s<495 then
              if s<489 then
                if s<486 then
                  if s<484 then
                    48375
                  else
                    48501+127*(s-484)
                else
                  48755+127*(s-486)
              else
                if s<492 then
                  49137+128*(s-489)
                else
                  49521+129*(s-492)
            else
              if s<501 then
                if s<498 then
                  if s<496 then
                    49908
                  else
                    50037+130*(s-496)
                else
                  50297+130*(s-498)
              else
                if s<504 then
                  50688+131*(s-501)
                else
                  51081+132*(s-504)
          else
            if s<519 then
              if s<513 then
                if s<510 then
                  if s<508 then
                    51477
                  else
                    51609+133*(s-508)
                else
                  51875+133*(s-510)
              else
                if s<516 then
                  52275+134*(s-513)
                else
                  52677+135*(s-516)
            else
              if s<525 then
                if s<522 then
                  if s<520 then
                    53082
                  else
                    53217+136*(s-520)
                else
                  53489+136*(s-522)
              else
                if s<528 then
                  53898+137*(s-525)
                else
                  54309+138*(s-528)
        else
          if s<555 then
            if s<543 then
              if s<537 then
                if s<534 then
                  if s<532 then
                    54723
                  else
                    54861+139*(s-532)
                else
                  55139+139*(s-534)
              else
                if s<540 then
                  55557+140*(s-537)
                else
                  55977+141*(s-540)
            else
              if s<549 then
                if s<546 then
                  if s<544 then
                    56400
                  else
                    56541+142*(s-544)
                else
                  56825+142*(s-546)
              else
                if s<552 then
                  57252+143*(s-549)
                else
                  57681+144*(s-552)
          else
            if s<567 then
              if s<561 then
                if s<558 then
                  if s<556 then
                    58113
                  else
                    58257+145*(s-556)
                else
                  58547+145*(s-558)
              else
                if s<564 then
                  58983+146*(s-561)
                else
                  59421+147*(s-564)
            else
              if s<573 then
                if s<570 then
                  if s<568 then
                    59862
                  else
                    60009+148*(s-568)
                else
                  60305+148*(s-570)
              else
                if s<576 then
                  60750+149*(s-573)
                else
                  61197+150*(s-576)
    else
      if s<677 then
        if s<628 then
          if s<604 then
            if s<592 then
              if s<586 then
                if s<583 then
                  61797+151*(s-580)
                else
                  if s<584 then
                    62250
                  else
                    62401+152*(s-584)
              else
                if s<589 then
                  62705+152*(s-586)
                else
                  63162+153*(s-589)
            else
              if s<598 then
                if s<595 then
                  63621+154*(s-592)
                else
                  if s<596 then
                    64083
                  else
                    64237+155*(s-596)
              else
                if s<601 then
                  64547+155*(s-598)
                else
                  65013+156*(s-601)
          else
            if s<616 then
              if s<610 then
                if s<607 then
                  65481+157*(s-604)
                else
                  if s<608 then
                    65952
                  else
                    66109+158*(s-608)
              else
                if s<613 then
                  66425+158*(s-610)
                else
                  66900+159*(s-613)
            else
              if s<622 then
                if s<619 then
                  67377+160*(s-616)
                else
                  if s<620 then
                    67857
                  else
                    68017+161*(s-620)
              else
                if s<625 then
                  68339+161*(s-622)
                else
                  68823+162*(s-625)
        else
          if s<652 then
            if s<640 then
              if s<634 then
                if s<631 then
                  69309+163*(s-628)
                else
                  if s<632 then
                    69798
                  else
                    69961+164*(s-632)
              else
                if s<637 then
                  70289+164*(s-634)
                else
                  70782+165*(s-637)
            else
              if s<646 then
                if s<643 then
                  71277+166*(s-640)
                else
                  if s<644 then
                    71775
                  else
                    71941+167*(s-644)
              else
                if s<649 then
                  72275+167*(s-646)
                else
                  72777+168*(s-649)
          else
            if s<664 then
              if s<658 then
                if s<655 then
                  73281+169*(s-652)
                else
                  if s<656 then
                    73788
                  else
                    73957+170*(s-656)
              else
                if s<661 then
                  74297+170*(s-658)
                else
                  74808+171*(s-661)
            else
              if s<670 then
                if s<667 then
                  75321+172*(s-664)
                else
                  if s<668 then
                    75837
                  else
                    76009+173*(s-668)
              else
                if s<673 then
                  76355+173*(s-670)
                else
                  76875+174*(s-673)
      else
        if s<725 then
          if s<701 then
            if s<689 then
              if s<683 then
                if s<680 then
                  77572+175*(s-677)
                else
                  if s<681 then
                    78097
                  else
                    78276+193*(s-681)
              else
                if s<686 then
                  if s<684 then
                    78663
                  else
                    78856+194*(s-684)
                else
                  if s<687 then
                    79244
                  else
                    79439+194*(s-687)
            else
              if s<695 then
                if s<692 then
                  79828+195*(s-689)
                else
                  80414+196*(s-692)
              else
                if s<698 then
                  if s<696 then
                    81002
                  else
                    81198+197*(s-696)
                else
                  81592+197*(s-698)
          else
            if s<713 then
              if s<707 then
                if s<704 then
                  82184+198*(s-701)
                else
                  if s<705 then
                    82778
                  else
                    82977+198*(s-705)
              else
                if s<710 then
                  if s<708 then
                    83374
                  else
                    83573+200*(s-708)
                else
                  if s<711 then
                    83973
                  else
                    84172+200*(s-711)
            else
              if s<719 then
                if s<716 then
                  if s<714 then
                    84573
                  else
                    84773+201*(s-714)
                else
                  if s<717 then
                    85175
                  else
                    85376+202*(s-717)
              else
                if s<722 then
                  85780+202*(s-719)
                else
                  86386+203*(s-722)
        else
          if s<749 then
            if s<737 then
              if s<731 then
                if s<728 then
                  if s<726 then
                    86995
                  else
                    87198+204*(s-726)
                else
                  if s<729 then
                    87605
                  else
                    87809+205*(s-729)
              else
                if s<734 then
                  88218+205*(s-731)
                else
                  if s<735 then
                    88833
                  else
                    89038+206*(s-735)
            else
              if s<743 then
                if s<740 then
                  89450+206*(s-737)
                else
                  if s<741 then
                    90069
                  else
                    90275+207*(s-741)
              else
                if s<746 then
                  if s<744 then
                    90690
                  else
                    90897+208*(s-744)
                else
                  91313+208*(s-746)
          else
            if s<761 then
              if s<755 then
                if s<752 then
                  91938+209*(s-749)
                else
                  if s<753 then
                    92565
                  else
                    92775+209*(s-753)
              else
                if s<758 then
                  if s<756 then
                    93194
                  else
                    93404+211*(s-756)
                else
                  if s<759 then
                    93826
                  else
                    94036+212*(s-759)
            else
              if s<767 then
                if s<764 then
                  if s<762 then
                    94459
                  else
                    94671+211*(s-762)
                else
                  if s<765 then
                    95094
                  else
                    95307+212*(s-765)
              else
                if s<770 then
                  95732+213*(s-767)
                else
                  96371+214*(s-770)

private theorem slice_0 :
    FiniteBooleanRows.slice 774 32 (row 97 values) 0=true := by decide +kernel

private theorem slice_1 :
    FiniteBooleanRows.slice 774 32 (row 97 values) 1=true := by decide +kernel

private theorem slice_2 :
    FiniteBooleanRows.slice 774 32 (row 97 values) 2=true := by decide +kernel

private theorem slice_3 :
    FiniteBooleanRows.slice 774 32 (row 97 values) 3=true := by decide +kernel

private theorem slice_4 :
    FiniteBooleanRows.slice 774 32 (row 97 values) 4=true := by decide +kernel

private theorem slice_5 :
    FiniteBooleanRows.slice 774 32 (row 97 values) 5=true := by decide +kernel

private theorem slice_6 :
    FiniteBooleanRows.slice 774 32 (row 97 values) 6=true := by decide +kernel

private theorem slice_7 :
    FiniteBooleanRows.slice 774 32 (row 97 values) 7=true := by decide +kernel

private theorem slice_8 :
    FiniteBooleanRows.slice 774 32 (row 97 values) 8=true := by decide +kernel

private theorem slice_9 :
    FiniteBooleanRows.slice 774 32 (row 97 values) 9=true := by decide +kernel

private theorem slice_10 :
    FiniteBooleanRows.slice 774 32 (row 97 values) 10=true := by decide +kernel

private theorem slice_11 :
    FiniteBooleanRows.slice 774 32 (row 97 values) 11=true := by decide +kernel

private theorem slice_12 :
    FiniteBooleanRows.slice 774 32 (row 97 values) 12=true := by decide +kernel

private theorem slice_13 :
    FiniteBooleanRows.slice 774 32 (row 97 values) 13=true := by decide +kernel

private theorem slice_14 :
    FiniteBooleanRows.slice 774 32 (row 97 values) 14=true := by decide +kernel

private theorem slice_15 :
    FiniteBooleanRows.slice 774 32 (row 97 values) 15=true := by decide +kernel

private theorem slice_16 :
    FiniteBooleanRows.slice 774 32 (row 97 values) 16=true := by decide +kernel

private theorem slice_17 :
    FiniteBooleanRows.slice 774 32 (row 97 values) 17=true := by decide +kernel

private theorem slice_18 :
    FiniteBooleanRows.slice 774 32 (row 97 values) 18=true := by decide +kernel

private theorem slice_19 :
    FiniteBooleanRows.slice 774 32 (row 97 values) 19=true := by decide +kernel

private theorem slice_20 :
    FiniteBooleanRows.slice 774 32 (row 97 values) 20=true := by decide +kernel

private theorem slice_21 :
    FiniteBooleanRows.slice 774 32 (row 97 values) 21=true := by decide +kernel

private theorem slice_22 :
    FiniteBooleanRows.slice 774 32 (row 97 values) 22=true := by decide +kernel

private theorem slice_23 :
    FiniteBooleanRows.slice 774 32 (row 97 values) 23=true := by decide +kernel

private theorem slice_24 :
    FiniteBooleanRows.slice 774 32 (row 97 values) 24=true := by decide +kernel

private theorem rows : (List.range (order 97+1)).all (row 97 values)=true := by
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

theorem profile : Nonempty (Profile 97) :=
  profile_from_rows 97 values rows (by decide +kernel)

#print axioms profile

end Erdos556External.Even47ProfileData97
