module
import all Erdos556External.Even47ProfileWitness
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini. Private profile certificate for the half-length 111. -/
namespace Erdos556External.Even47ProfileData111

open Erdos556External.Even47Numerics
open Erdos556External.Even47ProfileWitness
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def values (s : Nat) : Nat :=
  if s<443 then
    if s<221 then
      if s<110 then
        if s<55 then
          if s<27 then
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
              if s<20 then
                if s<16 then
                  if s<14 then
                    78
                  else
                    91+14*(s-14)
                else
                  if s<18 then
                    120+16*(s-16)
                  else
                    153+18*(s-18)
              else
                if s<23 then
                  if s<21 then
                    190
                  else
                    210+21*(s-21)
                else
                  if s<25 then
                    253+23*(s-23)
                  else
                    300+25*(s-25)
          else
            if s<41 then
              if s<34 then
                if s<30 then
                  if s<28 then
                    351
                  else
                    378+28*(s-28)
                else
                  if s<32 then
                    435+30*(s-30)
                  else
                    496+32*(s-32)
              else
                if s<37 then
                  if s<35 then
                    561
                  else
                    595+35*(s-35)
                else
                  if s<39 then
                    666+37*(s-37)
                  else
                    741+39*(s-39)
            else
              if s<48 then
                if s<44 then
                  if s<42 then
                    820
                  else
                    861+42*(s-42)
                else
                  if s<46 then
                    946+44*(s-44)
                  else
                    1035+46*(s-46)
              else
                if s<51 then
                  if s<49 then
                    1128
                  else
                    1176+49*(s-49)
                else
                  if s<53 then
                    1275+51*(s-51)
                  else
                    1378+53*(s-53)
        else
          if s<82 then
            if s<68 then
              if s<61 then
                if s<58 then
                  if s<56 then
                    1485
                  else
                    1540+56*(s-56)
                else
                  if s<59 then
                    1653
                  else
                    1711+59*(s-59)
              else
                if s<64 then
                  if s<62 then
                    1830
                  else
                    1891+62*(s-62)
                else
                  if s<66 then
                    2016+64*(s-64)
                  else
                    2145+66*(s-66)
            else
              if s<75 then
                if s<71 then
                  if s<69 then
                    2278
                  else
                    2346+69*(s-69)
                else
                  if s<73 then
                    2485+71*(s-71)
                  else
                    2628+73*(s-73)
              else
                if s<78 then
                  if s<76 then
                    2775
                  else
                    2850+76*(s-76)
                else
                  if s<80 then
                    3003+78*(s-78)
                  else
                    3160+80*(s-80)
          else
            if s<96 then
              if s<89 then
                if s<85 then
                  if s<83 then
                    3321
                  else
                    3403+83*(s-83)
                else
                  if s<87 then
                    3570+85*(s-85)
                  else
                    3741+87*(s-87)
              else
                if s<92 then
                  if s<90 then
                    3916
                  else
                    4005+90*(s-90)
                else
                  if s<94 then
                    4186+92*(s-92)
                  else
                    4371+94*(s-94)
            else
              if s<103 then
                if s<99 then
                  if s<97 then
                    4560
                  else
                    4656+97*(s-97)
                else
                  if s<101 then
                    4851+99*(s-99)
                  else
                    5050+101*(s-101)
              else
                if s<106 then
                  if s<104 then
                    5253
                  else
                    5356+104*(s-104)
                else
                  if s<108 then
                    5565+106*(s-106)
                  else
                    5778+108*(s-108)
      else
        if s<165 then
          if s<137 then
            if s<123 then
              if s<116 then
                if s<113 then
                  if s<111 then
                    5995
                  else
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
                  if s<121 then
                    7021+119*(s-119)
                  else
                    7260+121*(s-121)
            else
              if s<130 then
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
                if s<133 then
                  if s<131 then
                    8385
                  else
                    8515+131*(s-131)
                else
                  if s<135 then
                    8778+133*(s-133)
                  else
                    9045+135*(s-135)
          else
            if s<151 then
              if s<144 then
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
              if s<158 then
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
                if s<161 then
                  if s<159 then
                    12403
                  else
                    12561+159*(s-159)
                else
                  if s<163 then
                    12880+161*(s-161)
                  else
                    13203+163*(s-163)
        else
          if s<193 then
            if s<179 then
              if s<172 then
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
              if s<186 then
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
            if s<207 then
              if s<200 then
                if s<196 then
                  if s<194 then
                    18528
                  else
                    18721+194*(s-194)
                else
                  if s<198 then
                    19110+196*(s-196)
                  else
                    19503+198*(s-198)
              else
                if s<203 then
                  if s<201 then
                    19900
                  else
                    20100+201*(s-201)
                else
                  if s<205 then
                    20503+203*(s-203)
                  else
                    20910+205*(s-205)
            else
              if s<214 then
                if s<210 then
                  if s<208 then
                    21321
                  else
                    21528+208*(s-208)
                else
                  if s<212 then
                    21945+210*(s-210)
                  else
                    22366+212*(s-212)
              else
                if s<217 then
                  if s<215 then
                    22791
                  else
                    23005+215*(s-215)
                else
                  if s<219 then
                    23436+217*(s-217)
                  else
                    23871+219*(s-219)
    else
      if s<332 then
        if s<276 then
          if s<248 then
            if s<234 then
              if s<227 then
                if s<224 then
                  if s<222 then
                    24310
                  else
                    24311+2*(s-222)
                else
                  if s<225 then
                    24316
                  else
                    24320+5*(s-225)
              else
                if s<230 then
                  if s<228 then
                    24331
                  else
                    24338+8*(s-228)
                else
                  if s<232 then
                    24355+10*(s-230)
                  else
                    24376+12*(s-232)
            else
              if s<241 then
                if s<237 then
                  if s<235 then
                    24401
                  else
                    24415+15*(s-235)
                else
                  if s<239 then
                    24446+17*(s-237)
                  else
                    24481+19*(s-239)
              else
                if s<244 then
                  if s<242 then
                    24520
                  else
                    24541+22*(s-242)
                else
                  if s<246 then
                    24586+24*(s-244)
                  else
                    24635+26*(s-246)
          else
            if s<262 then
              if s<255 then
                if s<251 then
                  if s<249 then
                    24688
                  else
                    24716+29*(s-249)
                else
                  if s<253 then
                    24775+31*(s-251)
                  else
                    24838+33*(s-253)
              else
                if s<258 then
                  if s<256 then
                    24905
                  else
                    24940+36*(s-256)
                else
                  if s<260 then
                    25013+38*(s-258)
                  else
                    25090+40*(s-260)
            else
              if s<269 then
                if s<265 then
                  if s<263 then
                    25171
                  else
                    25213+43*(s-263)
                else
                  if s<267 then
                    25300+45*(s-265)
                  else
                    25391+47*(s-267)
              else
                if s<272 then
                  if s<270 then
                    25486
                  else
                    25535+50*(s-270)
                else
                  if s<274 then
                    25636+52*(s-272)
                  else
                    25741+54*(s-274)
        else
          if s<304 then
            if s<290 then
              if s<283 then
                if s<279 then
                  if s<277 then
                    25850
                  else
                    25906+57*(s-277)
                else
                  if s<281 then
                    26021+59*(s-279)
                  else
                    26140+61*(s-281)
              else
                if s<286 then
                  if s<284 then
                    26263
                  else
                    26326+64*(s-284)
                else
                  if s<288 then
                    26455+66*(s-286)
                  else
                    26588+68*(s-288)
            else
              if s<297 then
                if s<293 then
                  if s<291 then
                    26725
                  else
                    26795+71*(s-291)
                else
                  if s<295 then
                    26938+73*(s-293)
                  else
                    27085+75*(s-295)
              else
                if s<300 then
                  if s<298 then
                    27236
                  else
                    27313+78*(s-298)
                else
                  if s<302 then
                    27470+80*(s-300)
                  else
                    27631+82*(s-302)
          else
            if s<318 then
              if s<311 then
                if s<307 then
                  if s<305 then
                    27796
                  else
                    27880+85*(s-305)
                else
                  if s<309 then
                    28051+87*(s-307)
                  else
                    28226+89*(s-309)
              else
                if s<314 then
                  if s<312 then
                    28405
                  else
                    28496+92*(s-312)
                else
                  if s<316 then
                    28681+94*(s-314)
                  else
                    28870+96*(s-316)
            else
              if s<325 then
                if s<321 then
                  if s<319 then
                    29063
                  else
                    29161+99*(s-319)
                else
                  if s<323 then
                    29360+101*(s-321)
                  else
                    29563+103*(s-323)
              else
                if s<328 then
                  if s<326 then
                    29770
                  else
                    29875+106*(s-326)
                else
                  if s<330 then
                    30088+108*(s-328)
                  else
                    30305+110*(s-330)
      else
        if s<387 then
          if s<359 then
            if s<345 then
              if s<338 then
                if s<335 then
                  if s<333 then
                    30526
                  else
                    30638+113*(s-333)
                else
                  if s<336 then
                    30865
                  else
                    30980+116*(s-336)
              else
                if s<341 then
                  if s<339 then
                    31213
                  else
                    31331+119*(s-339)
                else
                  if s<343 then
                    31570+121*(s-341)
                  else
                    31813+123*(s-343)
            else
              if s<352 then
                if s<348 then
                  if s<346 then
                    32060
                  else
                    32185+126*(s-346)
                else
                  if s<350 then
                    32438+128*(s-348)
                  else
                    32695+130*(s-350)
              else
                if s<355 then
                  if s<353 then
                    32956
                  else
                    33088+133*(s-353)
                else
                  if s<357 then
                    33355+135*(s-355)
                  else
                    33626+137*(s-357)
          else
            if s<373 then
              if s<366 then
                if s<362 then
                  if s<360 then
                    33901
                  else
                    34040+140*(s-360)
                else
                  if s<364 then
                    34321+142*(s-362)
                  else
                    34606+144*(s-364)
              else
                if s<369 then
                  if s<367 then
                    34895
                  else
                    35041+147*(s-367)
                else
                  if s<371 then
                    35336+149*(s-369)
                  else
                    35635+151*(s-371)
            else
              if s<380 then
                if s<376 then
                  if s<374 then
                    35938
                  else
                    36091+154*(s-374)
                else
                  if s<378 then
                    36400+156*(s-376)
                  else
                    36713+158*(s-378)
              else
                if s<383 then
                  if s<381 then
                    37030
                  else
                    37190+161*(s-381)
                else
                  if s<385 then
                    37513+163*(s-383)
                  else
                    37840+165*(s-385)
        else
          if s<415 then
            if s<401 then
              if s<394 then
                if s<390 then
                  if s<388 then
                    38171
                  else
                    38338+168*(s-388)
                else
                  if s<392 then
                    38675+170*(s-390)
                  else
                    39016+172*(s-392)
              else
                if s<397 then
                  if s<395 then
                    39361
                  else
                    39535+175*(s-395)
                else
                  if s<399 then
                    39886+177*(s-397)
                  else
                    40241+179*(s-399)
            else
              if s<408 then
                if s<404 then
                  if s<402 then
                    40600
                  else
                    40781+182*(s-402)
                else
                  if s<406 then
                    41146+184*(s-404)
                  else
                    41515+186*(s-406)
              else
                if s<411 then
                  if s<409 then
                    41888
                  else
                    42076+189*(s-409)
                else
                  if s<413 then
                    42455+191*(s-411)
                  else
                    42838+193*(s-413)
          else
            if s<429 then
              if s<422 then
                if s<418 then
                  if s<416 then
                    43225
                  else
                    43420+196*(s-416)
                else
                  if s<420 then
                    43813+198*(s-418)
                  else
                    44210+200*(s-420)
              else
                if s<425 then
                  if s<423 then
                    44611
                  else
                    44813+203*(s-423)
                else
                  if s<427 then
                    45220+205*(s-425)
                  else
                    45631+207*(s-427)
            else
              if s<436 then
                if s<432 then
                  if s<430 then
                    46046
                  else
                    46255+210*(s-430)
                else
                  if s<434 then
                    46676+212*(s-432)
                  else
                    47101+214*(s-434)
              else
                if s<439 then
                  if s<437 then
                    47530
                  else
                    47746+217*(s-437)
                else
                  if s<441 then
                    48181+219*(s-439)
                  else
                    48620+221*(s-441)
  else
    if s<664 then
      if s<553 then
        if s<498 then
          if s<470 then
            if s<456 then
              if s<449 then
                if s<446 then
                  if s<444 then
                    48971
                  else
                    49087+117*(s-444)
                else
                  49321+117*(s-446)
              else
                if s<452 then
                  49673+118*(s-449)
                else
                  50027+119*(s-452)
            else
              if s<463 then
                if s<459 then
                  50503+120*(s-456)
                else
                  if s<461 then
                    50863+120*(s-459)
                  else
                    51104+121*(s-461)
              else
                if s<466 then
                  if s<464 then
                    51346
                  else
                    51467+122*(s-464)
                else
                  if s<468 then
                    51711+122*(s-466)
                  else
                    51955+123*(s-468)
          else
            if s<484 then
              if s<477 then
                if s<473 then
                  52201+123*(s-470)
                else
                  52571+124*(s-473)
              else
                if s<480 then
                  53068+125*(s-477)
                else
                  53443+126*(s-480)
            else
              if s<491 then
                if s<487 then
                  53947+127*(s-484)
                else
                  if s<489 then
                    54328+127*(s-487)
                  else
                    54583+128*(s-489)
              else
                if s<494 then
                  if s<492 then
                    54839
                  else
                    54967+129*(s-492)
                else
                  if s<496 then
                    55225+129*(s-494)
                  else
                    55483+130*(s-496)
        else
          if s<525 then
            if s<511 then
              if s<504 then
                if s<501 then
                  55743+130*(s-498)
                else
                  56134+131*(s-501)
              else
                if s<507 then
                  56527+132*(s-504)
                else
                  if s<509 then
                    56923+132*(s-507)
                  else
                    57188+133*(s-509)
            else
              if s<518 then
                if s<514 then
                  if s<512 then
                    57454
                  else
                    57587+134*(s-512)
                else
                  if s<516 then
                    57855+134*(s-514)
                  else
                    58123+135*(s-516)
              else
                if s<521 then
                  58393+135*(s-518)
                else
                  58799+136*(s-521)
          else
            if s<539 then
              if s<532 then
                if s<528 then
                  59344+137*(s-525)
                else
                  59755+138*(s-528)
              else
                if s<535 then
                  60307+139*(s-532)
                else
                  if s<537 then
                    60724+139*(s-535)
                  else
                    61003+140*(s-537)
            else
              if s<546 then
                if s<542 then
                  if s<540 then
                    61283
                  else
                    61423+141*(s-540)
                else
                  if s<544 then
                    61705+141*(s-542)
                  else
                    61987+142*(s-544)
              else
                if s<549 then
                  62271+142*(s-546)
                else
                  62698+143*(s-549)
      else
        if s<608 then
          if s<580 then
            if s<566 then
              if s<559 then
                if s<556 then
                  63271+144*(s-553)
                else
                  63703+145*(s-556)
              else
                if s<562 then
                  if s<560 then
                    64138
                  else
                    64283+146*(s-560)
                else
                  if s<564 then
                    64575+146*(s-562)
                  else
                    64867+147*(s-564)
            else
              if s<573 then
                if s<569 then
                  65161+147*(s-566)
                else
                  65603+148*(s-569)
              else
                if s<576 then
                  66196+149*(s-573)
                else
                  66643+150*(s-576)
          else
            if s<594 then
              if s<587 then
                if s<583 then
                  67243+151*(s-580)
                else
                  if s<585 then
                    67696+151*(s-583)
                  else
                    67999+152*(s-585)
              else
                if s<590 then
                  if s<588 then
                    68303
                  else
                    68455+153*(s-588)
                else
                  if s<592 then
                    68761+153*(s-590)
                  else
                    69067+154*(s-592)
            else
              if s<601 then
                if s<597 then
                  69375+154*(s-594)
                else
                  69838+155*(s-597)
              else
                if s<604 then
                  70459+156*(s-601)
                else
                  70927+157*(s-604)
        else
          if s<636 then
            if s<622 then
              if s<615 then
                if s<611 then
                  71555+158*(s-608)
                else
                  if s<613 then
                    72029+158*(s-611)
                  else
                    72346+159*(s-613)
              else
                if s<618 then
                  if s<616 then
                    72664
                  else
                    72823+160*(s-616)
                else
                  if s<620 then
                    73143+160*(s-618)
                  else
                    73463+161*(s-620)
            else
              if s<629 then
                if s<625 then
                  73785+161*(s-622)
                else
                  74269+162*(s-625)
              else
                if s<632 then
                  74918+163*(s-629)
                else
                  75407+164*(s-632)
          else
            if s<650 then
              if s<643 then
                if s<639 then
                  76063+165*(s-636)
                else
                  if s<641 then
                    76558+165*(s-639)
                  else
                    76889+166*(s-641)
              else
                if s<646 then
                  if s<644 then
                    77221
                  else
                    77387+167*(s-644)
                else
                  if s<648 then
                    77721+167*(s-646)
                  else
                    78055+168*(s-648)
            else
              if s<657 then
                if s<653 then
                  78391+168*(s-650)
                else
                  78896+169*(s-653)
              else
                if s<660 then
                  79573+170*(s-657)
                else
                  80083+171*(s-660)
    else
      if s<775 then
        if s<719 then
          if s<691 then
            if s<677 then
              if s<670 then
                if s<667 then
                  80767+172*(s-664)
                else
                  if s<668 then
                    81283
                  else
                    81455+173*(s-668)
              else
                if s<673 then
                  81801+173*(s-670)
                else
                  82321+174*(s-673)
            else
              if s<684 then
                if s<680 then
                  83018+175*(s-677)
                else
                  83543+176*(s-680)
              else
                if s<687 then
                  84247+177*(s-684)
                else
                  if s<689 then
                    84778+177*(s-687)
                  else
                    85133+178*(s-689)
          else
            if s<705 then
              if s<698 then
                if s<694 then
                  if s<692 then
                    85489
                  else
                    85667+179*(s-692)
                else
                  if s<696 then
                    86025+179*(s-694)
                  else
                    86383+180*(s-696)
              else
                if s<701 then
                  86743+180*(s-698)
                else
                  87284+181*(s-701)
            else
              if s<712 then
                if s<708 then
                  88009+182*(s-705)
                else
                  88555+183*(s-708)
              else
                if s<715 then
                  89287+184*(s-712)
                else
                  if s<717 then
                    89839+184*(s-715)
                  else
                    90208+185*(s-717)
        else
          if s<747 then
            if s<733 then
              if s<726 then
                if s<722 then
                  if s<720 then
                    90578
                  else
                    90763+186*(s-720)
                else
                  if s<724 then
                    91135+186*(s-722)
                  else
                    91507+187*(s-724)
              else
                if s<729 then
                  91881+187*(s-726)
                else
                  92443+188*(s-729)
            else
              if s<740 then
                if s<736 then
                  93196+189*(s-733)
                else
                  93763+190*(s-736)
              else
                if s<743 then
                  94523+191*(s-740)
                else
                  if s<745 then
                    95096+191*(s-743)
                  else
                    95479+192*(s-745)
          else
            if s<761 then
              if s<754 then
                if s<750 then
                  if s<748 then
                    95863
                  else
                    96055+193*(s-748)
                else
                  if s<752 then
                    96441+193*(s-750)
                  else
                    96827+194*(s-752)
              else
                if s<757 then
                  97215+194*(s-754)
                else
                  97798+195*(s-757)
            else
              if s<768 then
                if s<764 then
                  98579+196*(s-761)
                else
                  99183+218*(s-764)
              else
                if s<771 then
                  if s<769 then
                    100055
                  else
                    100274+218*(s-769)
                else
                  if s<773 then
                    100711+219*(s-771)
                  else
                    101150+219*(s-773)
      else
        if s<830 then
          if s<802 then
            if s<788 then
              if s<781 then
                if s<778 then
                  if s<776 then
                    101589
                  else
                    101809+221*(s-776)
                else
                  102250+221*(s-778)
              else
                if s<784 then
                  102913+222*(s-781)
                else
                  if s<786 then
                    103578+223*(s-784)
                  else
                    104023+223*(s-786)
            else
              if s<795 then
                if s<791 then
                  104469+223*(s-788)
                else
                  105138+224*(s-791)
              else
                if s<798 then
                  106035+225*(s-795)
                else
                  if s<800 then
                    106710+225*(s-798)
                  else
                    107161+225*(s-800)
          else
            if s<816 then
              if s<809 then
                if s<805 then
                  107613+226*(s-802)
                else
                  if s<807 then
                    108292+227*(s-805)
                  else
                    108746+228*(s-807)
              else
                if s<812 then
                  109201+228*(s-809)
                else
                  if s<814 then
                    109886+228*(s-812)
                  else
                    110343+229*(s-814)
            else
              if s<823 then
                if s<819 then
                  if s<817 then
                    110802
                  else
                    111031+230*(s-817)
                else
                  if s<821 then
                    111491+230*(s-819)
                  else
                    111951+231*(s-821)
              else
                if s<826 then
                  112413+231*(s-823)
                else
                  113107+232*(s-826)
        else
          if s<858 then
            if s<844 then
              if s<837 then
                if s<833 then
                  if s<831 then
                    114036
                  else
                    114268+233*(s-831)
                else
                  if s<835 then
                    114734+234*(s-833)
                  else
                    115201+234*(s-835)
              else
                if s<840 then
                  if s<838 then
                    115669
                  else
                    115904+234*(s-838)
                else
                  if s<842 then
                    116373+235*(s-840)
                  else
                    116843+236*(s-842)
            else
              if s<851 then
                if s<847 then
                  if s<845 then
                    117314
                  else
                    117550+237*(s-845)
                else
                  if s<849 then
                    118023+237*(s-847)
                  else
                    118496+237*(s-849)
              else
                if s<854 then
                  if s<852 then
                    118971
                  else
                    119208+238*(s-852)
                else
                  if s<856 then
                    119684+238*(s-854)
                  else
                    120161+238*(s-856)
          else
            if s<872 then
              if s<865 then
                if s<861 then
                  if s<859 then
                    120638
                  else
                    120878+239*(s-859)
                else
                  if s<863 then
                    121356+240*(s-861)
                  else
                    121836+241*(s-863)
              else
                if s<868 then
                  122317+241*(s-865)
                else
                  if s<870 then
                    123040+242*(s-868)
                  else
                    123523+242*(s-870)
            else
              if s<879 then
                if s<875 then
                  if s<873 then
                    124007
                  else
                    124250+242*(s-873)
                else
                  if s<877 then
                    124735+243*(s-875)
                  else
                    125221+244*(s-877)
              else
                if s<882 then
                  125709+244*(s-879)
                else
                  126441+245*(s-882)

private theorem slice_0 :
    FiniteBooleanRows.slice 886 32 (row 111 values) 0=true := by decide +kernel

private theorem slice_1 :
    FiniteBooleanRows.slice 886 32 (row 111 values) 1=true := by decide +kernel

private theorem slice_2 :
    FiniteBooleanRows.slice 886 32 (row 111 values) 2=true := by decide +kernel

private theorem slice_3 :
    FiniteBooleanRows.slice 886 32 (row 111 values) 3=true := by decide +kernel

private theorem slice_4 :
    FiniteBooleanRows.slice 886 32 (row 111 values) 4=true := by decide +kernel

private theorem slice_5 :
    FiniteBooleanRows.slice 886 32 (row 111 values) 5=true := by decide +kernel

private theorem slice_6 :
    FiniteBooleanRows.slice 886 32 (row 111 values) 6=true := by decide +kernel

private theorem slice_7 :
    FiniteBooleanRows.slice 886 32 (row 111 values) 7=true := by decide +kernel

private theorem slice_8 :
    FiniteBooleanRows.slice 886 32 (row 111 values) 8=true := by decide +kernel

private theorem slice_9 :
    FiniteBooleanRows.slice 886 32 (row 111 values) 9=true := by decide +kernel

private theorem slice_10 :
    FiniteBooleanRows.slice 886 32 (row 111 values) 10=true := by decide +kernel

private theorem slice_11 :
    FiniteBooleanRows.slice 886 32 (row 111 values) 11=true := by decide +kernel

private theorem slice_12 :
    FiniteBooleanRows.slice 886 32 (row 111 values) 12=true := by decide +kernel

private theorem slice_13 :
    FiniteBooleanRows.slice 886 32 (row 111 values) 13=true := by decide +kernel

private theorem slice_14 :
    FiniteBooleanRows.slice 886 32 (row 111 values) 14=true := by decide +kernel

private theorem slice_15 :
    FiniteBooleanRows.slice 886 32 (row 111 values) 15=true := by decide +kernel

private theorem slice_16 :
    FiniteBooleanRows.slice 886 32 (row 111 values) 16=true := by decide +kernel

private theorem slice_17 :
    FiniteBooleanRows.slice 886 32 (row 111 values) 17=true := by decide +kernel

private theorem slice_18 :
    FiniteBooleanRows.slice 886 32 (row 111 values) 18=true := by decide +kernel

private theorem slice_19 :
    FiniteBooleanRows.slice 886 32 (row 111 values) 19=true := by decide +kernel

private theorem slice_20 :
    FiniteBooleanRows.slice 886 32 (row 111 values) 20=true := by decide +kernel

private theorem slice_21 :
    FiniteBooleanRows.slice 886 32 (row 111 values) 21=true := by decide +kernel

private theorem slice_22 :
    FiniteBooleanRows.slice 886 32 (row 111 values) 22=true := by decide +kernel

private theorem slice_23 :
    FiniteBooleanRows.slice 886 32 (row 111 values) 23=true := by decide +kernel

private theorem slice_24 :
    FiniteBooleanRows.slice 886 32 (row 111 values) 24=true := by decide +kernel

private theorem slice_25 :
    FiniteBooleanRows.slice 886 32 (row 111 values) 25=true := by decide +kernel

private theorem slice_26 :
    FiniteBooleanRows.slice 886 32 (row 111 values) 26=true := by decide +kernel

private theorem slice_27 :
    FiniteBooleanRows.slice 886 32 (row 111 values) 27=true := by decide +kernel

private theorem rows : (List.range (order 111+1)).all (row 111 values)=true := by
  apply FiniteBooleanRows.of_slices (width := 32) (by decide)
  intro i within
  change i<28 at within
  have possible : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14
    ∨ i=15 ∨ i=16 ∨ i=17 ∨ i=18 ∨ i=19 ∨ i=20 ∨ i=21 ∨ i=22 ∨ i=23 ∨ i=24 ∨ i=25 ∨ i=26 ∨ i=27 := by omega
  rcases possible with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact slice_27

theorem profile : Nonempty (Profile 111) :=
  profile_from_rows 111 values rows (by decide +kernel)

#print axioms profile

end Erdos556External.Even47ProfileData111
