module
import all Erdos556External.Even47ProfileWitness
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini. Private profile certificate for the half-length 98. -/
namespace Erdos556External.Even47ProfileData98

open Erdos556External.Even47Numerics
open Erdos556External.Even47ProfileWitness
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def values (s : Nat) : Nat :=
  if s<391 then
    if s<195 then
      if s<97 then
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
                  if s<95 then
                    4278+93*(s-93)
                  else
                    4465+95*(s-95)
      else
        if s<146 then
          if s<121 then
            if s<109 then
              if s<103 then
                if s<100 then
                  if s<98 then
                    4656
                  else
                    4753+98*(s-98)
                else
                  if s<101 then
                    4950
                  else
                    5050+101*(s-101)
              else
                if s<106 then
                  if s<104 then
                    5253
                  else
                    5356+104*(s-104)
                else
                  if s<107 then
                    5565
                  else
                    5671+107*(s-107)
            else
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
                  if s<119 then
                    6903
                  else
                    7021+119*(s-119)
          else
            if s<133 then
              if s<127 then
                if s<124 then
                  if s<122 then
                    7260
                  else
                    7381+122*(s-122)
                else
                  if s<125 then
                    7626
                  else
                    7750+125*(s-125)
              else
                if s<130 then
                  if s<128 then
                    8001
                  else
                    8128+128*(s-128)
                else
                  if s<131 then
                    8385
                  else
                    8515+131*(s-131)
            else
              if s<139 then
                if s<136 then
                  if s<134 then
                    8778
                  else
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
                  if s<144 then
                    10011+142*(s-142)
                  else
                    10296+144*(s-144)
        else
          if s<170 then
            if s<158 then
              if s<152 then
                if s<149 then
                  if s<147 then
                    10585
                  else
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
                  if s<168 then
                    13861
                  else
                    14028+168*(s-168)
          else
            if s<182 then
              if s<176 then
                if s<173 then
                  if s<171 then
                    14365
                  else
                    14535+171*(s-171)
                else
                  if s<174 then
                    14878
                  else
                    15051+174*(s-174)
              else
                if s<179 then
                  if s<177 then
                    15400
                  else
                    15576+177*(s-177)
                else
                  if s<180 then
                    15931
                  else
                    16110+180*(s-180)
            else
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
      if s<293 then
        if s<244 then
          if s<219 then
            if s<207 then
              if s<201 then
                if s<198 then
                  if s<196 then
                    18915
                  else
                    18916+2*(s-196)
                else
                  if s<199 then
                    18921
                  else
                    18925+5*(s-199)
              else
                if s<204 then
                  if s<202 then
                    18936
                  else
                    18943+8*(s-202)
                else
                  if s<205 then
                    18960
                  else
                    18970+11*(s-205)
            else
              if s<213 then
                if s<210 then
                  if s<208 then
                    18993
                  else
                    19006+14*(s-208)
                else
                  if s<211 then
                    19035
                  else
                    19051+17*(s-211)
              else
                if s<216 then
                  if s<214 then
                    19086
                  else
                    19105+20*(s-214)
                else
                  if s<217 then
                    19146
                  else
                    19168+23*(s-217)
          else
            if s<231 then
              if s<225 then
                if s<222 then
                  if s<220 then
                    19215
                  else
                    19240+26*(s-220)
                else
                  if s<223 then
                    19293
                  else
                    19321+29*(s-223)
              else
                if s<228 then
                  if s<226 then
                    19380
                  else
                    19411+32*(s-226)
                else
                  if s<229 then
                    19476
                  else
                    19510+35*(s-229)
            else
              if s<237 then
                if s<234 then
                  if s<232 then
                    19581
                  else
                    19618+38*(s-232)
                else
                  if s<235 then
                    19695
                  else
                    19735+41*(s-235)
              else
                if s<240 then
                  if s<238 then
                    19818
                  else
                    19861+44*(s-238)
                else
                  if s<242 then
                    19950+46*(s-240)
                  else
                    20043+48*(s-242)
        else
          if s<268 then
            if s<256 then
              if s<250 then
                if s<247 then
                  if s<245 then
                    20140
                  else
                    20190+51*(s-245)
                else
                  if s<248 then
                    20293
                  else
                    20346+54*(s-248)
              else
                if s<253 then
                  if s<251 then
                    20455
                  else
                    20511+57*(s-251)
                else
                  if s<254 then
                    20626
                  else
                    20685+60*(s-254)
            else
              if s<262 then
                if s<259 then
                  if s<257 then
                    20806
                  else
                    20868+63*(s-257)
                else
                  if s<260 then
                    20995
                  else
                    21060+66*(s-260)
              else
                if s<265 then
                  if s<263 then
                    21193
                  else
                    21261+69*(s-263)
                else
                  if s<266 then
                    21400
                  else
                    21471+72*(s-266)
          else
            if s<280 then
              if s<274 then
                if s<271 then
                  if s<269 then
                    21616
                  else
                    21690+75*(s-269)
                else
                  if s<272 then
                    21841
                  else
                    21918+78*(s-272)
              else
                if s<277 then
                  if s<275 then
                    22075
                  else
                    22155+81*(s-275)
                else
                  if s<278 then
                    22318
                  else
                    22401+84*(s-278)
            else
              if s<286 then
                if s<283 then
                  if s<281 then
                    22570
                  else
                    22656+87*(s-281)
                else
                  if s<284 then
                    22831
                  else
                    22920+90*(s-284)
              else
                if s<289 then
                  if s<287 then
                    23101
                  else
                    23193+93*(s-287)
                else
                  if s<291 then
                    23380+95*(s-289)
                  else
                    23571+97*(s-291)
      else
        if s<342 then
          if s<317 then
            if s<305 then
              if s<299 then
                if s<296 then
                  if s<294 then
                    23766
                  else
                    23865+100*(s-294)
                else
                  if s<297 then
                    24066
                  else
                    24168+103*(s-297)
              else
                if s<302 then
                  if s<300 then
                    24375
                  else
                    24480+106*(s-300)
                else
                  if s<303 then
                    24693
                  else
                    24801+109*(s-303)
            else
              if s<311 then
                if s<308 then
                  if s<306 then
                    25020
                  else
                    25131+112*(s-306)
                else
                  if s<309 then
                    25356
                  else
                    25470+115*(s-309)
              else
                if s<314 then
                  if s<312 then
                    25701
                  else
                    25818+118*(s-312)
                else
                  if s<315 then
                    26055
                  else
                    26175+121*(s-315)
          else
            if s<329 then
              if s<323 then
                if s<320 then
                  if s<318 then
                    26418
                  else
                    26541+124*(s-318)
                else
                  if s<321 then
                    26790
                  else
                    26916+127*(s-321)
              else
                if s<326 then
                  if s<324 then
                    27171
                  else
                    27300+130*(s-324)
                else
                  if s<327 then
                    27561
                  else
                    27693+133*(s-327)
            else
              if s<335 then
                if s<332 then
                  if s<330 then
                    27960
                  else
                    28095+136*(s-330)
                else
                  if s<333 then
                    28368
                  else
                    28506+139*(s-333)
              else
                if s<338 then
                  if s<336 then
                    28785
                  else
                    28926+142*(s-336)
                else
                  if s<340 then
                    29211+144*(s-338)
                  else
                    29500+146*(s-340)
        else
          if s<366 then
            if s<354 then
              if s<348 then
                if s<345 then
                  if s<343 then
                    29793
                  else
                    29941+149*(s-343)
                else
                  if s<346 then
                    30240
                  else
                    30391+152*(s-346)
              else
                if s<351 then
                  if s<349 then
                    30696
                  else
                    30850+155*(s-349)
                else
                  if s<352 then
                    31161
                  else
                    31318+158*(s-352)
            else
              if s<360 then
                if s<357 then
                  if s<355 then
                    31635
                  else
                    31795+161*(s-355)
                else
                  if s<358 then
                    32118
                  else
                    32281+164*(s-358)
              else
                if s<363 then
                  if s<361 then
                    32610
                  else
                    32776+167*(s-361)
                else
                  if s<364 then
                    33111
                  else
                    33280+170*(s-364)
          else
            if s<378 then
              if s<372 then
                if s<369 then
                  if s<367 then
                    33621
                  else
                    33793+173*(s-367)
                else
                  if s<370 then
                    34140
                  else
                    34315+176*(s-370)
              else
                if s<375 then
                  if s<373 then
                    34668
                  else
                    34846+179*(s-373)
                else
                  if s<376 then
                    35205
                  else
                    35386+182*(s-376)
            else
              if s<384 then
                if s<381 then
                  if s<379 then
                    35751
                  else
                    35935+185*(s-379)
                else
                  if s<382 then
                    36306
                  else
                    36493+188*(s-382)
              else
                if s<387 then
                  if s<385 then
                    36870
                  else
                    37060+191*(s-385)
                else
                  if s<389 then
                    37443+193*(s-387)
                  else
                    37830+195*(s-389)
  else
    if s<586 then
      if s<488 then
        if s<439 then
          if s<415 then
            if s<403 then
              if s<397 then
                if s<394 then
                  if s<392 then
                    38181
                  else
                    38284+104*(s-392)
                else
                  38492+104*(s-394)
              else
                if s<400 then
                  38805+105*(s-397)
                else
                  39120+106*(s-400)
            else
              if s<409 then
                if s<406 then
                  if s<404 then
                    39438
                  else
                    39544+107*(s-404)
                else
                  39758+107*(s-406)
              else
                if s<412 then
                  40080+108*(s-409)
                else
                  40404+109*(s-412)
          else
            if s<427 then
              if s<421 then
                if s<418 then
                  if s<416 then
                    40731
                  else
                    40840+110*(s-416)
                else
                  41060+110*(s-418)
              else
                if s<424 then
                  41391+111*(s-421)
                else
                  41724+112*(s-424)
            else
              if s<433 then
                if s<430 then
                  if s<428 then
                    42060
                  else
                    42172+113*(s-428)
                else
                  42398+113*(s-430)
              else
                if s<436 then
                  42738+114*(s-433)
                else
                  43080+115*(s-436)
        else
          if s<463 then
            if s<451 then
              if s<445 then
                if s<442 then
                  if s<440 then
                    43425
                  else
                    43540+116*(s-440)
                else
                  43772+116*(s-442)
              else
                if s<448 then
                  44121+117*(s-445)
                else
                  44472+118*(s-448)
            else
              if s<457 then
                if s<454 then
                  if s<452 then
                    44826
                  else
                    44944+119*(s-452)
                else
                  45182+119*(s-454)
              else
                if s<460 then
                  45540+120*(s-457)
                else
                  45900+121*(s-460)
          else
            if s<475 then
              if s<469 then
                if s<466 then
                  if s<464 then
                    46263
                  else
                    46384+122*(s-464)
                else
                  46628+122*(s-466)
              else
                if s<472 then
                  46995+123*(s-469)
                else
                  47364+124*(s-472)
            else
              if s<481 then
                if s<478 then
                  if s<476 then
                    47736
                  else
                    47860+125*(s-476)
                else
                  48110+125*(s-478)
              else
                if s<484 then
                  48486+126*(s-481)
                else
                  48864+127*(s-484)
      else
        if s<537 then
          if s<512 then
            if s<500 then
              if s<494 then
                if s<491 then
                  49372+128*(s-488)
                else
                  if s<492 then
                    49756
                  else
                    49884+129*(s-492)
              else
                if s<497 then
                  50142+129*(s-494)
                else
                  50530+130*(s-497)
            else
              if s<506 then
                if s<503 then
                  50920+131*(s-500)
                else
                  if s<504 then
                    51313
                  else
                    51444+132*(s-504)
              else
                if s<509 then
                  51708+132*(s-506)
                else
                  52105+133*(s-509)
          else
            if s<524 then
              if s<518 then
                if s<515 then
                  52504+134*(s-512)
                else
                  if s<516 then
                    52906
                  else
                    53040+135*(s-516)
              else
                if s<521 then
                  53310+135*(s-518)
                else
                  53716+136*(s-521)
            else
              if s<530 then
                if s<527 then
                  54124+137*(s-524)
                else
                  if s<528 then
                    54535
                  else
                    54672+138*(s-528)
              else
                if s<533 then
                  54948+138*(s-530)
                else
                  55363+139*(s-533)
        else
          if s<561 then
            if s<549 then
              if s<543 then
                if s<540 then
                  55920+140*(s-537)
                else
                  56340+141*(s-540)
              else
                if s<546 then
                  if s<544 then
                    56763
                  else
                    56904+142*(s-544)
                else
                  57188+142*(s-546)
            else
              if s<555 then
                if s<552 then
                  57615+143*(s-549)
                else
                  58044+144*(s-552)
              else
                if s<558 then
                  if s<556 then
                    58476
                  else
                    58620+145*(s-556)
                else
                  58910+145*(s-558)
          else
            if s<573 then
              if s<567 then
                if s<564 then
                  59346+146*(s-561)
                else
                  59784+147*(s-564)
              else
                if s<570 then
                  if s<568 then
                    60225
                  else
                    60372+148*(s-568)
                else
                  60668+148*(s-570)
            else
              if s<579 then
                if s<576 then
                  61113+149*(s-573)
                else
                  61560+150*(s-576)
              else
                if s<582 then
                  if s<580 then
                    62010
                  else
                    62160+151*(s-580)
                else
                  if s<584 then
                    62462+151*(s-582)
                  else
                    62764+152*(s-584)
    else
      if s<684 then
        if s<635 then
          if s<610 then
            if s<598 then
              if s<592 then
                if s<589 then
                  63068+152*(s-586)
                else
                  63525+153*(s-589)
              else
                if s<595 then
                  63984+154*(s-592)
                else
                  if s<596 then
                    64446
                  else
                    64600+155*(s-596)
            else
              if s<604 then
                if s<601 then
                  64910+155*(s-598)
                else
                  65376+156*(s-601)
              else
                if s<607 then
                  65844+157*(s-604)
                else
                  if s<608 then
                    66315
                  else
                    66472+158*(s-608)
          else
            if s<622 then
              if s<616 then
                if s<613 then
                  66788+158*(s-610)
                else
                  67263+159*(s-613)
              else
                if s<619 then
                  67740+160*(s-616)
                else
                  if s<620 then
                    68220
                  else
                    68380+161*(s-620)
            else
              if s<628 then
                if s<625 then
                  68702+161*(s-622)
                else
                  69186+162*(s-625)
              else
                if s<631 then
                  69672+163*(s-628)
                else
                  if s<633 then
                    70161+163*(s-631)
                  else
                    70488+164*(s-633)
        else
          if s<659 then
            if s<647 then
              if s<641 then
                if s<638 then
                  if s<636 then
                    70816
                  else
                    70980+165*(s-636)
                else
                  71310+165*(s-638)
              else
                if s<644 then
                  71806+166*(s-641)
                else
                  72304+167*(s-644)
            else
              if s<653 then
                if s<650 then
                  if s<648 then
                    72805
                  else
                    72972+168*(s-648)
                else
                  73308+168*(s-650)
              else
                if s<656 then
                  73813+169*(s-653)
                else
                  74320+170*(s-656)
          else
            if s<671 then
              if s<665 then
                if s<662 then
                  if s<660 then
                    74830
                  else
                    75000+171*(s-660)
                else
                  75342+171*(s-662)
              else
                if s<668 then
                  75856+172*(s-665)
                else
                  76372+173*(s-668)
            else
              if s<677 then
                if s<674 then
                  if s<672 then
                    76891
                  else
                    77064+174*(s-672)
                else
                  77412+174*(s-674)
              else
                if s<680 then
                  77935+175*(s-677)
                else
                  78460+176*(s-680)
      else
        if s<733 then
          if s<708 then
            if s<696 then
              if s<690 then
                if s<687 then
                  79164+177*(s-684)
                else
                  79701+195*(s-687)
              else
                if s<693 then
                  if s<691 then
                    80287
                  else
                    80483+195*(s-691)
                else
                  if s<694 then
                    80875
                  else
                    81071+197*(s-694)
            else
              if s<702 then
                if s<699 then
                  if s<697 then
                    81464
                  else
                    81661+198*(s-697)
                else
                  82056+198*(s-699)
              else
                if s<705 then
                  if s<703 then
                    82650
                  else
                    82848+199*(s-703)
                else
                  83246+199*(s-705)
          else
            if s<720 then
              if s<714 then
                if s<711 then
                  83844+200*(s-708)
                else
                  if s<712 then
                    84444
                  else
                    84645+200*(s-712)
              else
                if s<717 then
                  if s<715 then
                    85046
                  else
                    85247+202*(s-715)
                else
                  85650+202*(s-717)
            else
              if s<726 then
                if s<723 then
                  if s<721 then
                    86257
                  else
                    86459+203*(s-721)
                else
                  if s<724 then
                    86865
                  else
                    87068+204*(s-724)
              else
                if s<729 then
                  if s<727 then
                    87475
                  else
                    87679+205*(s-727)
                else
                  if s<731 then
                    88088+205*(s-729)
                  else
                    88497+205*(s-731)
        else
          if s<757 then
            if s<745 then
              if s<739 then
                if s<736 then
                  if s<734 then
                    88908
                  else
                    89113+206*(s-734)
                else
                  if s<737 then
                    89525
                  else
                    89731+207*(s-737)
              else
                if s<742 then
                  90144+207*(s-739)
                else
                  if s<743 then
                    90766
                  else
                    90973+208*(s-743)
            else
              if s<751 then
                if s<748 then
                  if s<746 then
                    91389
                  else
                    91598+208*(s-746)
                else
                  92015+209*(s-748)
              else
                if s<754 then
                  if s<752 then
                    92643
                  else
                    92852+210*(s-752)
                else
                  if s<755 then
                    93272
                  else
                    93483+210*(s-755)
          else
            if s<769 then
              if s<763 then
                if s<760 then
                  93904+211*(s-757)
                else
                  if s<761 then
                    94538
                  else
                    94749+212*(s-761)
              else
                if s<766 then
                  if s<764 then
                    95174
                  else
                    95386+213*(s-764)
                else
                  95812+213*(s-766)
            else
              if s<775 then
                if s<772 then
                  if s<770 then
                    96452
                  else
                    96665+214*(s-770)
                else
                  if s<773 then
                    97094
                  else
                    97308+215*(s-773)
              else
                if s<778 then
                  97738+215*(s-775)
                else
                  98384+216*(s-778)

private theorem slice_0 :
    FiniteBooleanRows.slice 782 32 (row 98 values) 0=true := by decide +kernel

private theorem slice_1 :
    FiniteBooleanRows.slice 782 32 (row 98 values) 1=true := by decide +kernel

private theorem slice_2 :
    FiniteBooleanRows.slice 782 32 (row 98 values) 2=true := by decide +kernel

private theorem slice_3 :
    FiniteBooleanRows.slice 782 32 (row 98 values) 3=true := by decide +kernel

private theorem slice_4 :
    FiniteBooleanRows.slice 782 32 (row 98 values) 4=true := by decide +kernel

private theorem slice_5 :
    FiniteBooleanRows.slice 782 32 (row 98 values) 5=true := by decide +kernel

private theorem slice_6 :
    FiniteBooleanRows.slice 782 32 (row 98 values) 6=true := by decide +kernel

private theorem slice_7 :
    FiniteBooleanRows.slice 782 32 (row 98 values) 7=true := by decide +kernel

private theorem slice_8 :
    FiniteBooleanRows.slice 782 32 (row 98 values) 8=true := by decide +kernel

private theorem slice_9 :
    FiniteBooleanRows.slice 782 32 (row 98 values) 9=true := by decide +kernel

private theorem slice_10 :
    FiniteBooleanRows.slice 782 32 (row 98 values) 10=true := by decide +kernel

private theorem slice_11 :
    FiniteBooleanRows.slice 782 32 (row 98 values) 11=true := by decide +kernel

private theorem slice_12 :
    FiniteBooleanRows.slice 782 32 (row 98 values) 12=true := by decide +kernel

private theorem slice_13 :
    FiniteBooleanRows.slice 782 32 (row 98 values) 13=true := by decide +kernel

private theorem slice_14 :
    FiniteBooleanRows.slice 782 32 (row 98 values) 14=true := by decide +kernel

private theorem slice_15 :
    FiniteBooleanRows.slice 782 32 (row 98 values) 15=true := by decide +kernel

private theorem slice_16 :
    FiniteBooleanRows.slice 782 32 (row 98 values) 16=true := by decide +kernel

private theorem slice_17 :
    FiniteBooleanRows.slice 782 32 (row 98 values) 17=true := by decide +kernel

private theorem slice_18 :
    FiniteBooleanRows.slice 782 32 (row 98 values) 18=true := by decide +kernel

private theorem slice_19 :
    FiniteBooleanRows.slice 782 32 (row 98 values) 19=true := by decide +kernel

private theorem slice_20 :
    FiniteBooleanRows.slice 782 32 (row 98 values) 20=true := by decide +kernel

private theorem slice_21 :
    FiniteBooleanRows.slice 782 32 (row 98 values) 21=true := by decide +kernel

private theorem slice_22 :
    FiniteBooleanRows.slice 782 32 (row 98 values) 22=true := by decide +kernel

private theorem slice_23 :
    FiniteBooleanRows.slice 782 32 (row 98 values) 23=true := by decide +kernel

private theorem slice_24 :
    FiniteBooleanRows.slice 782 32 (row 98 values) 24=true := by decide +kernel

private theorem rows : (List.range (order 98+1)).all (row 98 values)=true := by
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

theorem profile : Nonempty (Profile 98) :=
  profile_from_rows 98 values rows (by decide +kernel)

#print axioms profile

end Erdos556External.Even47ProfileData98
