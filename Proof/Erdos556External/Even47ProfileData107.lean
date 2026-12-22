module
import all Erdos556External.Even47ProfileWitness
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini. Private profile certificate for the half-length 107. -/
namespace Erdos556External.Even47ProfileData107

open Erdos556External.Even47Numerics
open Erdos556External.Even47ProfileWitness
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def values (s : Nat) : Nat :=
  if s<427 then
    if s<213 then
      if s<106 then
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
          if s<79 then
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
              if s<72 then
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
                if s<75 then
                  if s<73 then
                    2556
                  else
                    2628+73*(s-73)
                else
                  if s<77 then
                    2775+75*(s-75)
                  else
                    2926+77*(s-77)
          else
            if s<92 then
              if s<85 then
                if s<82 then
                  if s<80 then
                    3081
                  else
                    3160+80*(s-80)
                else
                  if s<83 then
                    3321
                  else
                    3403+83*(s-83)
              else
                if s<88 then
                  if s<86 then
                    3570
                  else
                    3655+86*(s-86)
                else
                  if s<90 then
                    3828+88*(s-88)
                  else
                    4005+90*(s-90)
            else
              if s<99 then
                if s<95 then
                  if s<93 then
                    4186
                  else
                    4278+93*(s-93)
                else
                  if s<97 then
                    4465+95*(s-95)
                  else
                    4656+97*(s-97)
              else
                if s<102 then
                  if s<100 then
                    4851
                  else
                    4950+100*(s-100)
                else
                  if s<104 then
                    5151+102*(s-102)
                  else
                    5356+104*(s-104)
      else
        if s<159 then
          if s<132 then
            if s<119 then
              if s<112 then
                if s<109 then
                  if s<107 then
                    5565
                  else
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
                  if s<117 then
                    6555+115*(s-115)
                  else
                    6786+117*(s-117)
            else
              if s<125 then
                if s<122 then
                  if s<120 then
                    7021
                  else
                    7140+120*(s-120)
                else
                  if s<123 then
                    7381
                  else
                    7503+123*(s-123)
              else
                if s<128 then
                  if s<126 then
                    7750
                  else
                    7875+126*(s-126)
                else
                  if s<130 then
                    8128+128*(s-128)
                  else
                    8385+130*(s-130)
          else
            if s<145 then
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
                  if s<143 then
                    9870+141*(s-141)
                  else
                    10153+143*(s-143)
            else
              if s<152 then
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
                if s<155 then
                  if s<153 then
                    11476
                  else
                    11628+153*(s-153)
                else
                  if s<157 then
                    11935+155*(s-155)
                  else
                    12246+157*(s-157)
        else
          if s<186 then
            if s<172 then
              if s<165 then
                if s<162 then
                  if s<160 then
                    12561
                  else
                    12720+160*(s-160)
                else
                  if s<163 then
                    13041
                  else
                    13203+163*(s-163)
              else
                if s<168 then
                  if s<166 then
                    13530
                  else
                    13695+166*(s-166)
                else
                  if s<170 then
                    14028+168*(s-168)
                  else
                    14365+170*(s-170)
            else
              if s<179 then
                if s<175 then
                  if s<173 then
                    14706
                  else
                    14878+173*(s-173)
                else
                  if s<177 then
                    15225+175*(s-175)
                  else
                    15576+177*(s-177)
              else
                if s<182 then
                  if s<180 then
                    15931
                  else
                    16110+180*(s-180)
                else
                  if s<184 then
                    16471+182*(s-182)
                  else
                    16836+184*(s-184)
          else
            if s<199 then
              if s<192 then
                if s<189 then
                  if s<187 then
                    17205
                  else
                    17391+187*(s-187)
                else
                  if s<190 then
                    17766
                  else
                    17955+190*(s-190)
              else
                if s<195 then
                  if s<193 then
                    18336
                  else
                    18528+193*(s-193)
                else
                  if s<197 then
                    18915+195*(s-195)
                  else
                    19306+197*(s-197)
            else
              if s<206 then
                if s<202 then
                  if s<200 then
                    19701
                  else
                    19900+200*(s-200)
                else
                  if s<204 then
                    20301+202*(s-202)
                  else
                    20706+204*(s-204)
              else
                if s<209 then
                  if s<207 then
                    21115
                  else
                    21321+207*(s-207)
                else
                  if s<211 then
                    21736+209*(s-209)
                  else
                    22155+211*(s-211)
    else
      if s<320 then
        if s<266 then
          if s<239 then
            if s<226 then
              if s<219 then
                if s<216 then
                  if s<214 then
                    22578
                  else
                    22579+2*(s-214)
                else
                  if s<217 then
                    22584
                  else
                    22588+5*(s-217)
              else
                if s<222 then
                  if s<220 then
                    22599
                  else
                    22606+8*(s-220)
                else
                  if s<224 then
                    22623+10*(s-222)
                  else
                    22644+12*(s-224)
            else
              if s<232 then
                if s<229 then
                  if s<227 then
                    22669
                  else
                    22683+15*(s-227)
                else
                  if s<230 then
                    22714
                  else
                    22731+18*(s-230)
              else
                if s<235 then
                  if s<233 then
                    22768
                  else
                    22788+21*(s-233)
                else
                  if s<237 then
                    22831+23*(s-235)
                  else
                    22878+25*(s-237)
          else
            if s<252 then
              if s<245 then
                if s<242 then
                  if s<240 then
                    22929
                  else
                    22956+28*(s-240)
                else
                  if s<243 then
                    23013
                  else
                    23043+31*(s-243)
              else
                if s<248 then
                  if s<246 then
                    23106
                  else
                    23139+34*(s-246)
                else
                  if s<250 then
                    23208+36*(s-248)
                  else
                    23281+38*(s-250)
            else
              if s<259 then
                if s<255 then
                  if s<253 then
                    23358
                  else
                    23398+41*(s-253)
                else
                  if s<257 then
                    23481+43*(s-255)
                  else
                    23568+45*(s-257)
              else
                if s<262 then
                  if s<260 then
                    23659
                  else
                    23706+48*(s-260)
                else
                  if s<264 then
                    23803+50*(s-262)
                  else
                    23904+52*(s-264)
        else
          if s<293 then
            if s<279 then
              if s<272 then
                if s<269 then
                  if s<267 then
                    24009
                  else
                    24063+55*(s-267)
                else
                  if s<270 then
                    24174
                  else
                    24231+58*(s-270)
              else
                if s<275 then
                  if s<273 then
                    24348
                  else
                    24408+61*(s-273)
                else
                  if s<277 then
                    24531+63*(s-275)
                  else
                    24658+65*(s-277)
            else
              if s<286 then
                if s<282 then
                  if s<280 then
                    24789
                  else
                    24856+68*(s-280)
                else
                  if s<284 then
                    24993+70*(s-282)
                  else
                    25134+72*(s-284)
              else
                if s<289 then
                  if s<287 then
                    25279
                  else
                    25353+75*(s-287)
                else
                  if s<291 then
                    25504+77*(s-289)
                  else
                    25659+79*(s-291)
          else
            if s<306 then
              if s<299 then
                if s<296 then
                  if s<294 then
                    25818
                  else
                    25899+82*(s-294)
                else
                  if s<297 then
                    26064
                  else
                    26148+85*(s-297)
              else
                if s<302 then
                  if s<300 then
                    26319
                  else
                    26406+88*(s-300)
                else
                  if s<304 then
                    26583+90*(s-302)
                  else
                    26764+92*(s-304)
            else
              if s<313 then
                if s<309 then
                  if s<307 then
                    26949
                  else
                    27043+95*(s-307)
                else
                  if s<311 then
                    27234+97*(s-309)
                  else
                    27429+99*(s-311)
              else
                if s<316 then
                  if s<314 then
                    27628
                  else
                    27729+102*(s-314)
                else
                  if s<318 then
                    27934+104*(s-316)
                  else
                    28143+106*(s-318)
      else
        if s<373 then
          if s<346 then
            if s<333 then
              if s<326 then
                if s<323 then
                  if s<321 then
                    28356
                  else
                    28464+109*(s-321)
                else
                  if s<324 then
                    28683
                  else
                    28794+112*(s-324)
              else
                if s<329 then
                  if s<327 then
                    29019
                  else
                    29133+115*(s-327)
                else
                  if s<331 then
                    29364+117*(s-329)
                  else
                    29599+119*(s-331)
            else
              if s<339 then
                if s<336 then
                  if s<334 then
                    29838
                  else
                    29959+122*(s-334)
                else
                  if s<337 then
                    30204
                  else
                    30328+125*(s-337)
              else
                if s<342 then
                  if s<340 then
                    30579
                  else
                    30706+128*(s-340)
                else
                  if s<344 then
                    30963+130*(s-342)
                  else
                    31224+132*(s-344)
          else
            if s<359 then
              if s<352 then
                if s<349 then
                  if s<347 then
                    31489
                  else
                    31623+135*(s-347)
                else
                  if s<350 then
                    31894
                  else
                    32031+138*(s-350)
              else
                if s<355 then
                  if s<353 then
                    32308
                  else
                    32448+141*(s-353)
                else
                  if s<357 then
                    32731+143*(s-355)
                  else
                    33018+145*(s-357)
            else
              if s<366 then
                if s<362 then
                  if s<360 then
                    33309
                  else
                    33456+148*(s-360)
                else
                  if s<364 then
                    33753+150*(s-362)
                  else
                    34054+152*(s-364)
              else
                if s<369 then
                  if s<367 then
                    34359
                  else
                    34513+155*(s-367)
                else
                  if s<371 then
                    34824+157*(s-369)
                  else
                    35139+159*(s-371)
        else
          if s<400 then
            if s<386 then
              if s<379 then
                if s<376 then
                  if s<374 then
                    35458
                  else
                    35619+162*(s-374)
                else
                  if s<377 then
                    35944
                  else
                    36108+165*(s-377)
              else
                if s<382 then
                  if s<380 then
                    36439
                  else
                    36606+168*(s-380)
                else
                  if s<384 then
                    36943+170*(s-382)
                  else
                    37284+172*(s-384)
            else
              if s<393 then
                if s<389 then
                  if s<387 then
                    37629
                  else
                    37803+175*(s-387)
                else
                  if s<391 then
                    38154+177*(s-389)
                  else
                    38509+179*(s-391)
              else
                if s<396 then
                  if s<394 then
                    38868
                  else
                    39049+182*(s-394)
                else
                  if s<398 then
                    39414+184*(s-396)
                  else
                    39783+186*(s-398)
          else
            if s<413 then
              if s<406 then
                if s<403 then
                  if s<401 then
                    40156
                  else
                    40344+189*(s-401)
                else
                  if s<404 then
                    40723
                  else
                    40914+192*(s-404)
              else
                if s<409 then
                  if s<407 then
                    41299
                  else
                    41493+195*(s-407)
                else
                  if s<411 then
                    41884+197*(s-409)
                  else
                    42279+199*(s-411)
            else
              if s<420 then
                if s<416 then
                  if s<414 then
                    42678
                  else
                    42879+202*(s-414)
                else
                  if s<418 then
                    43284+204*(s-416)
                  else
                    43693+206*(s-418)
              else
                if s<423 then
                  if s<421 then
                    44106
                  else
                    44314+209*(s-421)
                else
                  if s<425 then
                    44733+211*(s-423)
                  else
                    45156+213*(s-425)
  else
    if s<640 then
      if s<533 then
        if s<480 then
          if s<453 then
            if s<440 then
              if s<433 then
                if s<430 then
                  if s<428 then
                    45507
                  else
                    45619+113*(s-428)
                else
                  45845+113*(s-430)
              else
                if s<436 then
                  46185+114*(s-433)
                else
                  46527+115*(s-436)
            else
              if s<446 then
                if s<443 then
                  46987+116*(s-440)
                else
                  if s<444 then
                    47335
                  else
                    47451+117*(s-444)
              else
                if s<449 then
                  47685+117*(s-446)
                else
                  48037+118*(s-449)
          else
            if s<466 then
              if s<459 then
                if s<456 then
                  48510+119*(s-453)
                else
                  48867+120*(s-456)
              else
                if s<462 then
                  if s<460 then
                    49227
                  else
                    49347+121*(s-460)
                else
                  if s<464 then
                    49589+121*(s-462)
                  else
                    49831+122*(s-464)
            else
              if s<473 then
                if s<469 then
                  50075+122*(s-466)
                else
                  50442+123*(s-469)
              else
                if s<476 then
                  50935+124*(s-473)
                else
                  51307+125*(s-476)
        else
          if s<506 then
            if s<493 then
              if s<486 then
                if s<483 then
                  51807+126*(s-480)
                else
                  if s<484 then
                    52185
                  else
                    52311+127*(s-484)
              else
                if s<489 then
                  52565+127*(s-486)
                else
                  52947+128*(s-489)
            else
              if s<499 then
                if s<496 then
                  53460+129*(s-493)
                else
                  53847+130*(s-496)
              else
                if s<502 then
                  if s<500 then
                    54237
                  else
                    54367+131*(s-500)
                else
                  if s<504 then
                    54629+131*(s-502)
                  else
                    54891+132*(s-504)
          else
            if s<519 then
              if s<512 then
                if s<509 then
                  55155+132*(s-506)
                else
                  55552+133*(s-509)
              else
                if s<515 then
                  55951+134*(s-512)
                else
                  if s<517 then
                    56353+134*(s-515)
                  else
                    56622+135*(s-517)
            else
              if s<526 then
                if s<522 then
                  if s<520 then
                    56892
                  else
                    57027+136*(s-520)
                else
                  if s<524 then
                    57299+136*(s-522)
                  else
                    57571+137*(s-524)
              else
                if s<529 then
                  57845+137*(s-526)
                else
                  58257+138*(s-529)
      else
        if s<586 then
          if s<559 then
            if s<546 then
              if s<539 then
                if s<536 then
                  58810+139*(s-533)
                else
                  59227+140*(s-536)
              else
                if s<542 then
                  if s<540 then
                    59647
                  else
                    59787+141*(s-540)
                else
                  if s<544 then
                    60069+141*(s-542)
                  else
                    60351+142*(s-544)
            else
              if s<552 then
                if s<549 then
                  60635+142*(s-546)
                else
                  61062+143*(s-549)
              else
                if s<555 then
                  61491+144*(s-552)
                else
                  if s<557 then
                    61923+144*(s-555)
                  else
                    62212+145*(s-557)
          else
            if s<572 then
              if s<565 then
                if s<562 then
                  if s<560 then
                    62502
                  else
                    62647+146*(s-560)
                else
                  62939+146*(s-562)
              else
                if s<568 then
                  63378+147*(s-565)
                else
                  63819+148*(s-568)
            else
              if s<579 then
                if s<575 then
                  64411+149*(s-572)
                else
                  if s<577 then
                    64858+149*(s-575)
                  else
                    65157+150*(s-577)
              else
                if s<582 then
                  if s<580 then
                    65457
                  else
                    65607+151*(s-580)
                else
                  if s<584 then
                    65909+151*(s-582)
                  else
                    66211+152*(s-584)
        else
          if s<613 then
            if s<599 then
              if s<592 then
                if s<589 then
                  66515+152*(s-586)
                else
                  66972+153*(s-589)
              else
                if s<595 then
                  67431+154*(s-592)
                else
                  if s<597 then
                    67893+154*(s-595)
                  else
                    68202+155*(s-597)
            else
              if s<606 then
                if s<602 then
                  if s<600 then
                    68512
                  else
                    68667+156*(s-600)
                else
                  if s<604 then
                    68979+156*(s-602)
                  else
                    69291+157*(s-604)
              else
                if s<609 then
                  69605+157*(s-606)
                else
                  70077+158*(s-609)
          else
            if s<626 then
              if s<619 then
                if s<616 then
                  70710+159*(s-613)
                else
                  71187+160*(s-616)
              else
                if s<622 then
                  if s<620 then
                    71667
                  else
                    71827+161*(s-620)
                else
                  if s<624 then
                    72149+161*(s-622)
                  else
                    72471+162*(s-624)
            else
              if s<633 then
                if s<629 then
                  72795+162*(s-626)
                else
                  73282+163*(s-629)
              else
                if s<636 then
                  73935+164*(s-633)
                else
                  74427+165*(s-636)
    else
      if s<747 then
        if s<693 then
          if s<666 then
            if s<653 then
              if s<646 then
                if s<643 then
                  75087+166*(s-640)
                else
                  if s<644 then
                    75585
                  else
                    75751+167*(s-644)
              else
                if s<649 then
                  76085+167*(s-646)
                else
                  76587+168*(s-649)
            else
              if s<659 then
                if s<656 then
                  77260+169*(s-653)
                else
                  77767+170*(s-656)
              else
                if s<662 then
                  if s<660 then
                    78277
                  else
                    78447+171*(s-660)
                else
                  if s<664 then
                    78789+171*(s-662)
                  else
                    79131+172*(s-664)
          else
            if s<679 then
              if s<672 then
                if s<669 then
                  79475+172*(s-666)
                else
                  79992+173*(s-669)
              else
                if s<675 then
                  80511+174*(s-672)
                else
                  if s<677 then
                    81033+174*(s-675)
                  else
                    81382+175*(s-677)
            else
              if s<686 then
                if s<682 then
                  if s<680 then
                    81732
                  else
                    81907+176*(s-680)
                else
                  if s<684 then
                    82259+176*(s-682)
                  else
                    82611+177*(s-684)
              else
                if s<689 then
                  82965+177*(s-686)
                else
                  83497+178*(s-689)
        else
          if s<720 then
            if s<706 then
              if s<699 then
                if s<696 then
                  84210+179*(s-693)
                else
                  84747+180*(s-696)
              else
                if s<702 then
                  if s<700 then
                    85287
                  else
                    85467+181*(s-700)
                else
                  if s<704 then
                    85829+181*(s-702)
                  else
                    86191+182*(s-704)
            else
              if s<713 then
                if s<709 then
                  86555+182*(s-706)
                else
                  87102+183*(s-709)
              else
                if s<716 then
                  87835+184*(s-713)
                else
                  88387+185*(s-716)
          else
            if s<733 then
              if s<726 then
                if s<723 then
                  89127+186*(s-720)
                else
                  if s<724 then
                    89685
                  else
                    89871+187*(s-724)
              else
                if s<729 then
                  90245+187*(s-726)
                else
                  90807+188*(s-729)
            else
              if s<740 then
                if s<736 then
                  91560+189*(s-733)
                else
                  92127+190*(s-736)
              else
                if s<743 then
                  92897+211*(s-740)
                else
                  if s<745 then
                    93530+211*(s-743)
                  else
                    93953+211*(s-745)
      else
        if s<800 then
          if s<773 then
            if s<760 then
              if s<753 then
                if s<750 then
                  if s<748 then
                    94376
                  else
                    94588+213*(s-748)
                else
                  95013+213*(s-750)
              else
                if s<756 then
                  if s<754 then
                    95653
                  else
                    95866+214*(s-754)
                else
                  if s<758 then
                    96294+214*(s-756)
                  else
                    96723+214*(s-758)
            else
              if s<766 then
                if s<763 then
                  if s<761 then
                    97152
                  else
                    97367+216*(s-761)
                else
                  97798+216*(s-763)
              else
                if s<769 then
                  98446+217*(s-766)
                else
                  if s<771 then
                    99097+217*(s-769)
                  else
                    99531+218*(s-771)
          else
            if s<786 then
              if s<779 then
                if s<776 then
                  99967+218*(s-773)
                else
                  100622+219*(s-776)
              else
                if s<782 then
                  if s<780 then
                    101279
                  else
                    101499+219*(s-780)
                else
                  if s<784 then
                    101938+220*(s-782)
                  else
                    102379+220*(s-784)
            else
              if s<793 then
                if s<789 then
                  if s<787 then
                    102820
                  else
                    103041+222*(s-787)
                else
                  103484+222*(s-789)
              else
                if s<796 then
                  104373+223*(s-793)
                else
                  if s<798 then
                    105042+223*(s-796)
                  else
                    105489+224*(s-798)
        else
          if s<827 then
            if s<813 then
              if s<806 then
                if s<803 then
                  if s<801 then
                    105937
                  else
                    106161+225*(s-801)
                else
                  if s<804 then
                    106610
                  else
                    106835+226*(s-804)
              else
                if s<809 then
                  107286+226*(s-806)
                else
                  if s<811 then
                    107964+226*(s-809)
                  else
                    108417+227*(s-811)
            else
              if s<820 then
                if s<816 then
                  if s<814 then
                    108871
                  else
                    109098+228*(s-814)
                else
                  if s<818 then
                    109553+228*(s-816)
                  else
                    110010+228*(s-818)
              else
                if s<823 then
                  110467+229*(s-820)
                else
                  111154+230*(s-823)
          else
            if s<840 then
              if s<833 then
                if s<830 then
                  if s<828 then
                    112074
                  else
                    112304+231*(s-828)
                else
                  if s<831 then
                    112766
                  else
                    112997+232*(s-831)
              else
                if s<836 then
                  113460+232*(s-833)
                else
                  if s<838 then
                    114157+232*(s-836)
                  else
                    114622+233*(s-838)
            else
              if s<847 then
                if s<843 then
                  115088+234*(s-840)
                else
                  if s<845 then
                    115790+234*(s-843)
                  else
                    116258+235*(s-845)
              else
                if s<850 then
                  116728+235*(s-847)
                else
                  117434+236*(s-850)

private theorem slice_0 :
    FiniteBooleanRows.slice 854 32 (row 107 values) 0=true := by decide +kernel

private theorem slice_1 :
    FiniteBooleanRows.slice 854 32 (row 107 values) 1=true := by decide +kernel

private theorem slice_2 :
    FiniteBooleanRows.slice 854 32 (row 107 values) 2=true := by decide +kernel

private theorem slice_3 :
    FiniteBooleanRows.slice 854 32 (row 107 values) 3=true := by decide +kernel

private theorem slice_4 :
    FiniteBooleanRows.slice 854 32 (row 107 values) 4=true := by decide +kernel

private theorem slice_5 :
    FiniteBooleanRows.slice 854 32 (row 107 values) 5=true := by decide +kernel

private theorem slice_6 :
    FiniteBooleanRows.slice 854 32 (row 107 values) 6=true := by decide +kernel

private theorem slice_7 :
    FiniteBooleanRows.slice 854 32 (row 107 values) 7=true := by decide +kernel

private theorem slice_8 :
    FiniteBooleanRows.slice 854 32 (row 107 values) 8=true := by decide +kernel

private theorem slice_9 :
    FiniteBooleanRows.slice 854 32 (row 107 values) 9=true := by decide +kernel

private theorem slice_10 :
    FiniteBooleanRows.slice 854 32 (row 107 values) 10=true := by decide +kernel

private theorem slice_11 :
    FiniteBooleanRows.slice 854 32 (row 107 values) 11=true := by decide +kernel

private theorem slice_12 :
    FiniteBooleanRows.slice 854 32 (row 107 values) 12=true := by decide +kernel

private theorem slice_13 :
    FiniteBooleanRows.slice 854 32 (row 107 values) 13=true := by decide +kernel

private theorem slice_14 :
    FiniteBooleanRows.slice 854 32 (row 107 values) 14=true := by decide +kernel

private theorem slice_15 :
    FiniteBooleanRows.slice 854 32 (row 107 values) 15=true := by decide +kernel

private theorem slice_16 :
    FiniteBooleanRows.slice 854 32 (row 107 values) 16=true := by decide +kernel

private theorem slice_17 :
    FiniteBooleanRows.slice 854 32 (row 107 values) 17=true := by decide +kernel

private theorem slice_18 :
    FiniteBooleanRows.slice 854 32 (row 107 values) 18=true := by decide +kernel

private theorem slice_19 :
    FiniteBooleanRows.slice 854 32 (row 107 values) 19=true := by decide +kernel

private theorem slice_20 :
    FiniteBooleanRows.slice 854 32 (row 107 values) 20=true := by decide +kernel

private theorem slice_21 :
    FiniteBooleanRows.slice 854 32 (row 107 values) 21=true := by decide +kernel

private theorem slice_22 :
    FiniteBooleanRows.slice 854 32 (row 107 values) 22=true := by decide +kernel

private theorem slice_23 :
    FiniteBooleanRows.slice 854 32 (row 107 values) 23=true := by decide +kernel

private theorem slice_24 :
    FiniteBooleanRows.slice 854 32 (row 107 values) 24=true := by decide +kernel

private theorem slice_25 :
    FiniteBooleanRows.slice 854 32 (row 107 values) 25=true := by decide +kernel

private theorem slice_26 :
    FiniteBooleanRows.slice 854 32 (row 107 values) 26=true := by decide +kernel

private theorem rows : (List.range (order 107+1)).all (row 107 values)=true := by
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

theorem profile : Nonempty (Profile 107) :=
  profile_from_rows 107 values rows (by decide +kernel)

#print axioms profile

end Erdos556External.Even47ProfileData107
