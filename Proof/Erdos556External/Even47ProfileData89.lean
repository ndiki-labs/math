module
import all Erdos556External.Even47ProfileWitness
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini. Private profile certificate for the half-length 89. -/
namespace Erdos556External.Even47ProfileData89

open Erdos556External.Even47Numerics
open Erdos556External.Even47ProfileWitness
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def values (s : Nat) : Nat :=
  if s<355 then
    if s<177 then
      if s<88 then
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
              if s<82 then
                if s<79 then
                  2926+77*(s-77)
                else
                  if s<80 then
                    3081
                  else
                    3160+80*(s-80)
              else
                if s<85 then
                  if s<83 then
                    3321
                  else
                    3403+83*(s-83)
                else
                  if s<86 then
                    3570
                  else
                    3655+86*(s-86)
      else
        if s<132 then
          if s<110 then
            if s<99 then
              if s<93 then
                if s<90 then
                  3828+88*(s-88)
                else
                  if s<91 then
                    4005
                  else
                    4095+91*(s-91)
              else
                if s<96 then
                  if s<94 then
                    4278
                  else
                    4371+94*(s-94)
                else
                  if s<97 then
                    4560
                  else
                    4656+97*(s-97)
            else
              if s<104 then
                if s<101 then
                  4851+99*(s-99)
                else
                  if s<102 then
                    5050
                  else
                    5151+102*(s-102)
              else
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
            if s<121 then
              if s<115 then
                if s<112 then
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
              if s<126 then
                if s<123 then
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
          if s<154 then
            if s<143 then
              if s<137 then
                if s<134 then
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
                  if s<141 then
                    9730
                  else
                    9870+141*(s-141)
            else
              if s<148 then
                if s<145 then
                  10153+143*(s-143)
                else
                  if s<146 then
                    10440
                  else
                    10585+146*(s-146)
              else
                if s<151 then
                  if s<149 then
                    10878
                  else
                    11026+149*(s-149)
                else
                  if s<152 then
                    11325
                  else
                    11476+152*(s-152)
          else
            if s<165 then
              if s<159 then
                if s<156 then
                  11781+154*(s-154)
                else
                  if s<157 then
                    12090
                  else
                    12246+157*(s-157)
              else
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
              if s<171 then
                if s<168 then
                  if s<166 then
                    13530
                  else
                    13695+166*(s-166)
                else
                  if s<169 then
                    14028
                  else
                    14196+169*(s-169)
              else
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
      if s<266 then
        if s<221 then
          if s<199 then
            if s<188 then
              if s<182 then
                if s<179 then
                  15576+1*(s-177)
                else
                  if s<180 then
                    15579
                  else
                    15582+4*(s-180)
              else
                if s<185 then
                  if s<183 then
                    15591
                  else
                    15597+7*(s-183)
                else
                  if s<186 then
                    15612
                  else
                    15621+10*(s-186)
            else
              if s<193 then
                if s<190 then
                  15642+12*(s-188)
                else
                  if s<191 then
                    15667
                  else
                    15681+15*(s-191)
              else
                if s<196 then
                  if s<194 then
                    15712
                  else
                    15729+18*(s-194)
                else
                  if s<197 then
                    15766
                  else
                    15786+21*(s-197)
          else
            if s<210 then
              if s<204 then
                if s<201 then
                  15829+23*(s-199)
                else
                  if s<202 then
                    15876
                  else
                    15901+26*(s-202)
              else
                if s<207 then
                  if s<205 then
                    15954
                  else
                    15982+29*(s-205)
                else
                  if s<208 then
                    16041
                  else
                    16072+32*(s-208)
            else
              if s<215 then
                if s<212 then
                  16137+34*(s-210)
                else
                  if s<213 then
                    16206
                  else
                    16242+37*(s-213)
              else
                if s<218 then
                  if s<216 then
                    16317
                  else
                    16356+40*(s-216)
                else
                  if s<219 then
                    16437
                  else
                    16479+43*(s-219)
        else
          if s<243 then
            if s<232 then
              if s<226 then
                if s<223 then
                  16566+45*(s-221)
                else
                  if s<224 then
                    16657
                  else
                    16704+48*(s-224)
              else
                if s<229 then
                  if s<227 then
                    16801
                  else
                    16851+51*(s-227)
                else
                  if s<230 then
                    16954
                  else
                    17007+54*(s-230)
            else
              if s<237 then
                if s<234 then
                  17116+56*(s-232)
                else
                  if s<235 then
                    17229
                  else
                    17287+59*(s-235)
              else
                if s<240 then
                  if s<238 then
                    17406
                  else
                    17467+62*(s-238)
                else
                  if s<241 then
                    17592
                  else
                    17656+65*(s-241)
          else
            if s<254 then
              if s<248 then
                if s<245 then
                  17787+67*(s-243)
                else
                  if s<246 then
                    17922
                  else
                    17991+70*(s-246)
              else
                if s<251 then
                  if s<249 then
                    18132
                  else
                    18204+73*(s-249)
                else
                  if s<252 then
                    18351
                  else
                    18426+76*(s-252)
            else
              if s<260 then
                if s<257 then
                  if s<255 then
                    18579
                  else
                    18657+79*(s-255)
                else
                  if s<258 then
                    18816
                  else
                    18897+82*(s-258)
              else
                if s<263 then
                  if s<261 then
                    19062
                  else
                    19146+85*(s-261)
                else
                  if s<264 then
                    19317
                  else
                    19404+88*(s-264)
      else
        if s<310 then
          if s<288 then
            if s<277 then
              if s<271 then
                if s<268 then
                  19581+90*(s-266)
                else
                  if s<269 then
                    19762
                  else
                    19854+93*(s-269)
              else
                if s<274 then
                  if s<272 then
                    20041
                  else
                    20136+96*(s-272)
                else
                  if s<275 then
                    20329
                  else
                    20427+99*(s-275)
            else
              if s<282 then
                if s<279 then
                  20626+101*(s-277)
                else
                  if s<280 then
                    20829
                  else
                    20932+104*(s-280)
              else
                if s<285 then
                  if s<283 then
                    21141
                  else
                    21247+107*(s-283)
                else
                  if s<286 then
                    21462
                  else
                    21571+110*(s-286)
          else
            if s<299 then
              if s<293 then
                if s<290 then
                  21792+112*(s-288)
                else
                  if s<291 then
                    22017
                  else
                    22131+115*(s-291)
              else
                if s<296 then
                  if s<294 then
                    22362
                  else
                    22479+118*(s-294)
                else
                  if s<297 then
                    22716
                  else
                    22836+121*(s-297)
            else
              if s<304 then
                if s<301 then
                  23079+123*(s-299)
                else
                  if s<302 then
                    23326
                  else
                    23451+126*(s-302)
              else
                if s<307 then
                  if s<305 then
                    23704
                  else
                    23832+129*(s-305)
                else
                  if s<308 then
                    24091
                  else
                    24222+132*(s-308)
        else
          if s<332 then
            if s<321 then
              if s<315 then
                if s<312 then
                  24487+134*(s-310)
                else
                  if s<313 then
                    24756
                  else
                    24892+137*(s-313)
              else
                if s<318 then
                  if s<316 then
                    25167
                  else
                    25306+140*(s-316)
                else
                  if s<319 then
                    25587
                  else
                    25729+143*(s-319)
            else
              if s<326 then
                if s<323 then
                  26016+145*(s-321)
                else
                  if s<324 then
                    26307
                  else
                    26454+148*(s-324)
              else
                if s<329 then
                  if s<327 then
                    26751
                  else
                    26901+151*(s-327)
                else
                  if s<330 then
                    27204
                  else
                    27357+154*(s-330)
          else
            if s<343 then
              if s<337 then
                if s<334 then
                  27666+156*(s-332)
                else
                  if s<335 then
                    27979
                  else
                    28137+159*(s-335)
              else
                if s<340 then
                  if s<338 then
                    28456
                  else
                    28617+162*(s-338)
                else
                  if s<341 then
                    28942
                  else
                    29106+165*(s-341)
            else
              if s<349 then
                if s<346 then
                  if s<344 then
                    29437
                  else
                    29604+168*(s-344)
                else
                  if s<347 then
                    29941
                  else
                    30111+171*(s-347)
              else
                if s<352 then
                  if s<350 then
                    30454
                  else
                    30627+174*(s-350)
                else
                  if s<353 then
                    30976
                  else
                    31152+177*(s-353)
  else
    if s<532 then
      if s<443 then
        if s<399 then
          if s<377 then
            if s<366 then
              if s<360 then
                if s<357 then
                  31503+94*(s-355)
                else
                  31692+95*(s-357)
              else
                if s<363 then
                  31977+96*(s-360)
                else
                  if s<364 then
                    32265
                  else
                    32361+97*(s-364)
            else
              if s<371 then
                if s<368 then
                  32555+97*(s-366)
                else
                  32749+98*(s-368)
              else
                if s<374 then
                  if s<372 then
                    33043
                  else
                    33141+99*(s-372)
                else
                  33339+99*(s-374)
          else
            if s<388 then
              if s<382 then
                if s<379 then
                  33637+100*(s-377)
                else
                  if s<380 then
                    33837
                  else
                    33937+101*(s-380)
              else
                if s<385 then
                  34139+101*(s-382)
                else
                  34443+102*(s-385)
            else
              if s<393 then
                34749+103*(s-388)
              else
                if s<396 then
                  35265+104*(s-393)
                else
                  35577+105*(s-396)
        else
          if s<421 then
            if s<410 then
              if s<404 then
                if s<401 then
                  35892+105*(s-399)
                else
                  36103+106*(s-401)
              else
                if s<407 then
                  36421+107*(s-404)
                else
                  if s<408 then
                    36742
                  else
                    36849+108*(s-408)
            else
              if s<415 then
                if s<412 then
                  37065+108*(s-410)
                else
                  37281+109*(s-412)
              else
                if s<418 then
                  if s<416 then
                    37608
                  else
                    37717+110*(s-416)
                else
                  37937+110*(s-418)
          else
            if s<432 then
              if s<426 then
                if s<423 then
                  38268+111*(s-421)
                else
                  if s<424 then
                    38490
                  else
                    38601+112*(s-424)
              else
                if s<429 then
                  38825+112*(s-426)
                else
                  39162+113*(s-429)
            else
              if s<437 then
                39501+114*(s-432)
              else
                if s<440 then
                  40072+115*(s-437)
                else
                  40417+116*(s-440)
      else
        if s<487 then
          if s<465 then
            if s<454 then
              if s<448 then
                if s<445 then
                  40765+116*(s-443)
                else
                  40998+117*(s-445)
              else
                if s<451 then
                  41349+118*(s-448)
                else
                  if s<452 then
                    41703
                  else
                    41821+119*(s-452)
            else
              if s<459 then
                if s<456 then
                  42059+119*(s-454)
                else
                  42297+120*(s-456)
              else
                if s<462 then
                  if s<460 then
                    42657
                  else
                    42777+121*(s-460)
                else
                  43019+121*(s-462)
          else
            if s<476 then
              if s<470 then
                if s<467 then
                  43383+122*(s-465)
                else
                  if s<468 then
                    43627
                  else
                    43749+123*(s-468)
              else
                if s<473 then
                  43995+123*(s-470)
                else
                  44365+124*(s-473)
            else
              if s<481 then
                44737+125*(s-476)
              else
                if s<484 then
                  45363+126*(s-481)
                else
                  45741+127*(s-484)
        else
          if s<509 then
            if s<498 then
              if s<492 then
                if s<489 then
                  46122+127*(s-487)
                else
                  46377+128*(s-489)
              else
                if s<495 then
                  46761+129*(s-492)
                else
                  if s<496 then
                    47148
                  else
                    47277+130*(s-496)
            else
              if s<503 then
                if s<500 then
                  47537+130*(s-498)
                else
                  47797+131*(s-500)
              else
                if s<506 then
                  if s<504 then
                    48190
                  else
                    48321+132*(s-504)
                else
                  48585+132*(s-506)
          else
            if s<520 then
              if s<514 then
                if s<511 then
                  48982+133*(s-509)
                else
                  if s<512 then
                    49248
                  else
                    49381+134*(s-512)
              else
                if s<517 then
                  49649+134*(s-514)
                else
                  50052+135*(s-517)
            else
              if s<526 then
                if s<523 then
                  50457+136*(s-520)
                else
                  if s<524 then
                    50865
                  else
                    51001+137*(s-524)
              else
                if s<529 then
                  51275+137*(s-526)
                else
                  51687+138*(s-529)
    else
      if s<621 then
        if s<576 then
          if s<554 then
            if s<543 then
              if s<537 then
                52101+139*(s-532)
              else
                if s<540 then
                  52797+140*(s-537)
                else
                  53217+141*(s-540)
            else
              if s<548 then
                if s<545 then
                  53640+141*(s-543)
                else
                  53923+142*(s-545)
              else
                if s<551 then
                  54349+143*(s-548)
                else
                  if s<552 then
                    54778
                  else
                    54921+144*(s-552)
          else
            if s<565 then
              if s<559 then
                if s<556 then
                  55209+144*(s-554)
                else
                  55497+145*(s-556)
              else
                if s<562 then
                  if s<560 then
                    55932
                  else
                    56077+146*(s-560)
                else
                  56369+146*(s-562)
            else
              if s<570 then
                if s<567 then
                  56808+147*(s-565)
                else
                  if s<568 then
                    57102
                  else
                    57249+148*(s-568)
              else
                if s<573 then
                  57545+148*(s-570)
                else
                  57990+149*(s-573)
        else
          if s<598 then
            if s<587 then
              if s<581 then
                58437+150*(s-576)
              else
                if s<584 then
                  59188+151*(s-581)
                else
                  59641+152*(s-584)
            else
              if s<592 then
                if s<589 then
                  60097+152*(s-587)
                else
                  60402+153*(s-589)
              else
                if s<595 then
                  60861+154*(s-592)
                else
                  if s<596 then
                    61323
                  else
                    61477+155*(s-596)
          else
            if s<609 then
              if s<603 then
                if s<600 then
                  61787+155*(s-598)
                else
                  62097+156*(s-600)
              else
                if s<606 then
                  if s<604 then
                    62565
                  else
                    62721+157*(s-604)
                else
                  63035+157*(s-606)
            else
              if s<615 then
                if s<612 then
                  63507+158*(s-609)
                else
                  63981+159*(s-612)
              else
                if s<618 then
                  if s<616 then
                    64458
                  else
                    64617+160*(s-616)
                else
                  64937+160*(s-618)
      else
        if s<665 then
          if s<643 then
            if s<632 then
              if s<626 then
                if s<623 then
                  65418+161*(s-621)
                else
                  if s<624 then
                    65740
                  else
                    65901+162*(s-624)
              else
                if s<629 then
                  66225+162*(s-626)
                else
                  66712+163*(s-629)
            else
              if s<637 then
                if s<634 then
                  67201+164*(s-632)
                else
                  if s<635 then
                    67529
                  else
                    67695+179*(s-635)
              else
                if s<640 then
                  if s<638 then
                    68054
                  else
                    68234+181*(s-638)
                else
                  68595+181*(s-640)
          else
            if s<654 then
              if s<648 then
                if s<645 then
                  69138+182*(s-643)
                else
                  69501+182*(s-645)
              else
                if s<651 then
                  if s<649 then
                    70048
                  else
                    70230+183*(s-649)
                else
                  if s<652 then
                    70596
                  else
                    70780+183*(s-652)
            else
              if s<659 then
                if s<656 then
                  71147+184*(s-654)
                else
                  if s<657 then
                    71515
                  else
                    71700+184*(s-657)
              else
                if s<662 then
                  if s<660 then
                    72069
                  else
                    72254+186*(s-660)
                else
                  72625+186*(s-662)
        else
          if s<687 then
            if s<676 then
              if s<670 then
                73183+187*(s-665)
              else
                if s<673 then
                  74118+188*(s-670)
                else
                  if s<674 then
                    74682
                  else
                    74870+189*(s-674)
            else
              if s<681 then
                if s<678 then
                  75248+189*(s-676)
                else
                  if s<679 then
                    75626
                  else
                    75816+189*(s-679)
              else
                if s<684 then
                  if s<682 then
                    76195
                  else
                    76386+190*(s-682)
                else
                  76767+191*(s-684)
          else
            if s<698 then
              if s<692 then
                if s<689 then
                  77340+192*(s-687)
                else
                  if s<690 then
                    77723
                  else
                    77915+193*(s-690)
              else
                if s<695 then
                  78300+193*(s-692)
                else
                  if s<696 then
                    78879
                  else
                    79072+194*(s-696)
            else
              if s<704 then
                if s<701 then
                  79460+194*(s-698)
                else
                  80043+195*(s-701)
              else
                if s<707 then
                  if s<705 then
                    80628
                  else
                    80823+196*(s-705)
                else
                  if s<708 then
                    81215
                  else
                    81411+197*(s-708)

private theorem slice_0 :
    FiniteBooleanRows.slice 710 32 (row 89 values) 0=true := by decide +kernel

private theorem slice_1 :
    FiniteBooleanRows.slice 710 32 (row 89 values) 1=true := by decide +kernel

private theorem slice_2 :
    FiniteBooleanRows.slice 710 32 (row 89 values) 2=true := by decide +kernel

private theorem slice_3 :
    FiniteBooleanRows.slice 710 32 (row 89 values) 3=true := by decide +kernel

private theorem slice_4 :
    FiniteBooleanRows.slice 710 32 (row 89 values) 4=true := by decide +kernel

private theorem slice_5 :
    FiniteBooleanRows.slice 710 32 (row 89 values) 5=true := by decide +kernel

private theorem slice_6 :
    FiniteBooleanRows.slice 710 32 (row 89 values) 6=true := by decide +kernel

private theorem slice_7 :
    FiniteBooleanRows.slice 710 32 (row 89 values) 7=true := by decide +kernel

private theorem slice_8 :
    FiniteBooleanRows.slice 710 32 (row 89 values) 8=true := by decide +kernel

private theorem slice_9 :
    FiniteBooleanRows.slice 710 32 (row 89 values) 9=true := by decide +kernel

private theorem slice_10 :
    FiniteBooleanRows.slice 710 32 (row 89 values) 10=true := by decide +kernel

private theorem slice_11 :
    FiniteBooleanRows.slice 710 32 (row 89 values) 11=true := by decide +kernel

private theorem slice_12 :
    FiniteBooleanRows.slice 710 32 (row 89 values) 12=true := by decide +kernel

private theorem slice_13 :
    FiniteBooleanRows.slice 710 32 (row 89 values) 13=true := by decide +kernel

private theorem slice_14 :
    FiniteBooleanRows.slice 710 32 (row 89 values) 14=true := by decide +kernel

private theorem slice_15 :
    FiniteBooleanRows.slice 710 32 (row 89 values) 15=true := by decide +kernel

private theorem slice_16 :
    FiniteBooleanRows.slice 710 32 (row 89 values) 16=true := by decide +kernel

private theorem slice_17 :
    FiniteBooleanRows.slice 710 32 (row 89 values) 17=true := by decide +kernel

private theorem slice_18 :
    FiniteBooleanRows.slice 710 32 (row 89 values) 18=true := by decide +kernel

private theorem slice_19 :
    FiniteBooleanRows.slice 710 32 (row 89 values) 19=true := by decide +kernel

private theorem slice_20 :
    FiniteBooleanRows.slice 710 32 (row 89 values) 20=true := by decide +kernel

private theorem slice_21 :
    FiniteBooleanRows.slice 710 32 (row 89 values) 21=true := by decide +kernel

private theorem slice_22 :
    FiniteBooleanRows.slice 710 32 (row 89 values) 22=true := by decide +kernel

private theorem rows : (List.range (order 89+1)).all (row 89 values)=true := by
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

theorem profile : Nonempty (Profile 89) :=
  profile_from_rows 89 values rows (by decide +kernel)

#print axioms profile

end Erdos556External.Even47ProfileData89
