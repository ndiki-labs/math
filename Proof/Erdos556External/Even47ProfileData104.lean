module
import all Erdos556External.Even47ProfileWitness
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini. Private profile certificate for the half-length 104. -/
namespace Erdos556External.Even47ProfileData104

open Erdos556External.Even47Numerics
open Erdos556External.Even47ProfileWitness
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def values (s : Nat) : Nat :=
  if s<415 then
    if s<207 then
      if s<103 then
        if s<51 then
          if s<25 then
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
                  if s<23 then
                    210+21*(s-21)
                  else
                    253+23*(s-23)
          else
            if s<38 then
              if s<31 then
                if s<28 then
                  if s<26 then
                    300
                  else
                    325+26*(s-26)
                else
                  if s<29 then
                    378
                  else
                    406+29*(s-29)
              else
                if s<34 then
                  if s<32 then
                    465
                  else
                    496+32*(s-32)
                else
                  if s<36 then
                    561+34*(s-34)
                  else
                    630+36*(s-36)
            else
              if s<44 then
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
                if s<47 then
                  if s<45 then
                    946
                  else
                    990+45*(s-45)
                else
                  if s<49 then
                    1081+47*(s-47)
                  else
                    1176+49*(s-49)
        else
          if s<77 then
            if s<64 then
              if s<57 then
                if s<54 then
                  if s<52 then
                    1275
                  else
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
                  if s<62 then
                    1770+60*(s-60)
                  else
                    1891+62*(s-62)
            else
              if s<70 then
                if s<67 then
                  if s<65 then
                    2016
                  else
                    2080+65*(s-65)
                else
                  if s<68 then
                    2211
                  else
                    2278+68*(s-68)
              else
                if s<73 then
                  if s<71 then
                    2415
                  else
                    2485+71*(s-71)
                else
                  if s<75 then
                    2628+73*(s-73)
                  else
                    2775+75*(s-75)
          else
            if s<90 then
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
                  if s<88 then
                    3655+86*(s-86)
                  else
                    3828+88*(s-88)
            else
              if s<96 then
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
        if s<155 then
          if s<129 then
            if s<116 then
              if s<109 then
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
                if s<112 then
                  if s<110 then
                    5886
                  else
                    5995+110*(s-110)
                else
                  if s<114 then
                    6216+112*(s-112)
                  else
                    6441+114*(s-114)
            else
              if s<122 then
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
                if s<125 then
                  if s<123 then
                    7381
                  else
                    7503+123*(s-123)
                else
                  if s<127 then
                    7750+125*(s-125)
                  else
                    8001+127*(s-127)
          else
            if s<142 then
              if s<135 then
                if s<132 then
                  if s<130 then
                    8256
                  else
                    8385+130*(s-130)
                else
                  if s<133 then
                    8646
                  else
                    8778+133*(s-133)
              else
                if s<138 then
                  if s<136 then
                    9045
                  else
                    9180+136*(s-136)
                else
                  if s<140 then
                    9453+138*(s-138)
                  else
                    9730+140*(s-140)
            else
              if s<148 then
                if s<145 then
                  if s<143 then
                    10011
                  else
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
                  if s<153 then
                    11325+151*(s-151)
                  else
                    11628+153*(s-153)
        else
          if s<181 then
            if s<168 then
              if s<161 then
                if s<158 then
                  if s<156 then
                    11935
                  else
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
                  if s<166 then
                    13366+164*(s-164)
                  else
                    13695+166*(s-166)
            else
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
                  if s<179 then
                    15576+177*(s-177)
                  else
                    15931+179*(s-179)
          else
            if s<194 then
              if s<187 then
                if s<184 then
                  if s<182 then
                    16290
                  else
                    16471+182*(s-182)
                else
                  if s<185 then
                    16836
                  else
                    17020+185*(s-185)
              else
                if s<190 then
                  if s<188 then
                    17391
                  else
                    17578+188*(s-188)
                else
                  if s<192 then
                    17955+190*(s-190)
                  else
                    18336+192*(s-192)
            else
              if s<200 then
                if s<197 then
                  if s<195 then
                    18721
                  else
                    18915+195*(s-195)
                else
                  if s<198 then
                    19306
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
      if s<311 then
        if s<259 then
          if s<233 then
            if s<220 then
              if s<213 then
                if s<210 then
                  if s<208 then
                    21321
                  else
                    21322+2*(s-208)
                else
                  if s<211 then
                    21327
                  else
                    21331+5*(s-211)
              else
                if s<216 then
                  if s<214 then
                    21342
                  else
                    21349+8*(s-214)
                else
                  if s<218 then
                    21366+10*(s-216)
                  else
                    21387+12*(s-218)
            else
              if s<226 then
                if s<223 then
                  if s<221 then
                    21412
                  else
                    21426+15*(s-221)
                else
                  if s<224 then
                    21457
                  else
                    21474+18*(s-224)
              else
                if s<229 then
                  if s<227 then
                    21511
                  else
                    21531+21*(s-227)
                else
                  if s<231 then
                    21574+23*(s-229)
                  else
                    21621+25*(s-231)
          else
            if s<246 then
              if s<239 then
                if s<236 then
                  if s<234 then
                    21672
                  else
                    21699+28*(s-234)
                else
                  if s<237 then
                    21756
                  else
                    21786+31*(s-237)
              else
                if s<242 then
                  if s<240 then
                    21849
                  else
                    21882+34*(s-240)
                else
                  if s<244 then
                    21951+36*(s-242)
                  else
                    22024+38*(s-244)
            else
              if s<252 then
                if s<249 then
                  if s<247 then
                    22101
                  else
                    22141+41*(s-247)
                else
                  if s<250 then
                    22224
                  else
                    22267+44*(s-250)
              else
                if s<255 then
                  if s<253 then
                    22356
                  else
                    22402+47*(s-253)
                else
                  if s<257 then
                    22497+49*(s-255)
                  else
                    22596+51*(s-257)
        else
          if s<285 then
            if s<272 then
              if s<265 then
                if s<262 then
                  if s<260 then
                    22699
                  else
                    22752+54*(s-260)
                else
                  if s<263 then
                    22861
                  else
                    22917+57*(s-263)
              else
                if s<268 then
                  if s<266 then
                    23032
                  else
                    23091+60*(s-266)
                else
                  if s<270 then
                    23212+62*(s-268)
                  else
                    23337+64*(s-270)
            else
              if s<278 then
                if s<275 then
                  if s<273 then
                    23466
                  else
                    23532+67*(s-273)
                else
                  if s<276 then
                    23667
                  else
                    23736+70*(s-276)
              else
                if s<281 then
                  if s<279 then
                    23877
                  else
                    23949+73*(s-279)
                else
                  if s<283 then
                    24096+75*(s-281)
                  else
                    24247+77*(s-283)
          else
            if s<298 then
              if s<291 then
                if s<288 then
                  if s<286 then
                    24402
                  else
                    24481+80*(s-286)
                else
                  if s<289 then
                    24642
                  else
                    24724+83*(s-289)
              else
                if s<294 then
                  if s<292 then
                    24891
                  else
                    24976+86*(s-292)
                else
                  if s<296 then
                    25149+88*(s-294)
                  else
                    25326+90*(s-296)
            else
              if s<304 then
                if s<301 then
                  if s<299 then
                    25507
                  else
                    25599+93*(s-299)
                else
                  if s<302 then
                    25786
                  else
                    25881+96*(s-302)
              else
                if s<307 then
                  if s<305 then
                    26074
                  else
                    26172+99*(s-305)
                else
                  if s<309 then
                    26371+101*(s-307)
                  else
                    26574+103*(s-309)
      else
        if s<363 then
          if s<337 then
            if s<324 then
              if s<317 then
                if s<314 then
                  if s<312 then
                    26781
                  else
                    26886+106*(s-312)
                else
                  if s<315 then
                    27099
                  else
                    27207+109*(s-315)
              else
                if s<320 then
                  if s<318 then
                    27426
                  else
                    27537+112*(s-318)
                else
                  if s<322 then
                    27762+114*(s-320)
                  else
                    27991+116*(s-322)
            else
              if s<330 then
                if s<327 then
                  if s<325 then
                    28224
                  else
                    28342+119*(s-325)
                else
                  if s<328 then
                    28581
                  else
                    28702+122*(s-328)
              else
                if s<333 then
                  if s<331 then
                    28947
                  else
                    29071+125*(s-331)
                else
                  if s<335 then
                    29322+127*(s-333)
                  else
                    29577+129*(s-335)
          else
            if s<350 then
              if s<343 then
                if s<340 then
                  if s<338 then
                    29836
                  else
                    29967+132*(s-338)
                else
                  if s<341 then
                    30232
                  else
                    30366+135*(s-341)
              else
                if s<346 then
                  if s<344 then
                    30637
                  else
                    30774+138*(s-344)
                else
                  if s<348 then
                    31051+140*(s-346)
                  else
                    31332+142*(s-348)
            else
              if s<356 then
                if s<353 then
                  if s<351 then
                    31617
                  else
                    31761+145*(s-351)
                else
                  if s<354 then
                    32052
                  else
                    32199+148*(s-354)
              else
                if s<359 then
                  if s<357 then
                    32496
                  else
                    32646+151*(s-357)
                else
                  if s<361 then
                    32949+153*(s-359)
                  else
                    33256+155*(s-361)
        else
          if s<389 then
            if s<376 then
              if s<369 then
                if s<366 then
                  if s<364 then
                    33567
                  else
                    33724+158*(s-364)
                else
                  if s<367 then
                    34041
                  else
                    34201+161*(s-367)
              else
                if s<372 then
                  if s<370 then
                    34524
                  else
                    34687+164*(s-370)
                else
                  if s<374 then
                    35016+166*(s-372)
                  else
                    35349+168*(s-374)
            else
              if s<382 then
                if s<379 then
                  if s<377 then
                    35686
                  else
                    35856+171*(s-377)
                else
                  if s<380 then
                    36199
                  else
                    36372+174*(s-380)
              else
                if s<385 then
                  if s<383 then
                    36721
                  else
                    36897+177*(s-383)
                else
                  if s<387 then
                    37252+179*(s-385)
                  else
                    37611+181*(s-387)
          else
            if s<402 then
              if s<395 then
                if s<392 then
                  if s<390 then
                    37974
                  else
                    38157+184*(s-390)
                else
                  if s<393 then
                    38526
                  else
                    38712+187*(s-393)
              else
                if s<398 then
                  if s<396 then
                    39087
                  else
                    39276+190*(s-396)
                else
                  if s<400 then
                    39657+192*(s-398)
                  else
                    40042+194*(s-400)
            else
              if s<408 then
                if s<405 then
                  if s<403 then
                    40431
                  else
                    40627+197*(s-403)
                else
                  if s<406 then
                    41022
                  else
                    41221+200*(s-406)
              else
                if s<411 then
                  if s<409 then
                    41622
                  else
                    41824+203*(s-409)
                else
                  if s<413 then
                    42231+205*(s-411)
                  else
                    42642+207*(s-413)
  else
    if s<622 then
      if s<518 then
        if s<466 then
          if s<440 then
            if s<427 then
              if s<421 then
                if s<418 then
                  if s<416 then
                    42993
                  else
                    43102+110*(s-416)
                else
                  43322+110*(s-418)
              else
                if s<424 then
                  43653+111*(s-421)
                else
                  43986+112*(s-424)
            else
              if s<433 then
                if s<430 then
                  if s<428 then
                    44322
                  else
                    44434+113*(s-428)
                else
                  44660+113*(s-430)
              else
                if s<436 then
                  45000+114*(s-433)
                else
                  45342+115*(s-436)
          else
            if s<453 then
              if s<446 then
                if s<443 then
                  45802+116*(s-440)
                else
                  if s<444 then
                    46150
                  else
                    46266+117*(s-444)
              else
                if s<449 then
                  46500+117*(s-446)
                else
                  46852+118*(s-449)
            else
              if s<459 then
                if s<456 then
                  47325+119*(s-453)
                else
                  47682+120*(s-456)
              else
                if s<462 then
                  if s<460 then
                    48042
                  else
                    48162+121*(s-460)
                else
                  if s<464 then
                    48404+121*(s-462)
                  else
                    48646+122*(s-464)
        else
          if s<492 then
            if s<479 then
              if s<472 then
                if s<469 then
                  48890+122*(s-466)
                else
                  49257+123*(s-469)
              else
                if s<475 then
                  49626+124*(s-472)
                else
                  if s<477 then
                    49998+124*(s-475)
                  else
                    50247+125*(s-477)
            else
              if s<485 then
                if s<482 then
                  if s<480 then
                    50497
                  else
                    50622+126*(s-480)
                else
                  50874+126*(s-482)
              else
                if s<488 then
                  51253+127*(s-485)
                else
                  51634+128*(s-488)
          else
            if s<505 then
              if s<498 then
                if s<495 then
                  52146+129*(s-492)
                else
                  if s<496 then
                    52533
                  else
                    52662+130*(s-496)
              else
                if s<501 then
                  52922+130*(s-498)
                else
                  53313+131*(s-501)
            else
              if s<511 then
                if s<508 then
                  53838+132*(s-505)
                else
                  54234+133*(s-508)
              else
                if s<514 then
                  if s<512 then
                    54633
                  else
                    54766+134*(s-512)
                else
                  if s<516 then
                    55034+134*(s-514)
                  else
                    55302+135*(s-516)
      else
        if s<570 then
          if s<544 then
            if s<531 then
              if s<524 then
                if s<521 then
                  55572+135*(s-518)
                else
                  55978+136*(s-521)
              else
                if s<527 then
                  56386+137*(s-524)
                else
                  if s<529 then
                    56797+137*(s-527)
                  else
                    57072+138*(s-529)
            else
              if s<537 then
                if s<534 then
                  if s<532 then
                    57348
                  else
                    57486+139*(s-532)
                else
                  57764+139*(s-534)
              else
                if s<540 then
                  58182+140*(s-537)
                else
                  58602+141*(s-540)
          else
            if s<557 then
              if s<550 then
                if s<547 then
                  59166+142*(s-544)
                else
                  if s<548 then
                    59592
                  else
                    59734+143*(s-548)
              else
                if s<553 then
                  60020+143*(s-550)
                else
                  60450+144*(s-553)
            else
              if s<563 then
                if s<560 then
                  61027+145*(s-557)
                else
                  61462+146*(s-560)
              else
                if s<566 then
                  if s<564 then
                    61900
                  else
                    62046+147*(s-564)
                else
                  if s<568 then
                    62340+147*(s-566)
                  else
                    62634+148*(s-568)
        else
          if s<596 then
            if s<583 then
              if s<576 then
                if s<573 then
                  62930+148*(s-570)
                else
                  63375+149*(s-573)
              else
                if s<579 then
                  63822+150*(s-576)
                else
                  if s<581 then
                    64272+150*(s-579)
                  else
                    64573+151*(s-581)
            else
              if s<589 then
                if s<586 then
                  if s<584 then
                    64875
                  else
                    65026+152*(s-584)
                else
                  65330+152*(s-586)
              else
                if s<592 then
                  65787+153*(s-589)
                else
                  66246+154*(s-592)
          else
            if s<609 then
              if s<602 then
                if s<599 then
                  66862+155*(s-596)
                else
                  if s<600 then
                    67327
                  else
                    67482+156*(s-600)
              else
                if s<605 then
                  67794+156*(s-602)
                else
                  68263+157*(s-605)
            else
              if s<615 then
                if s<612 then
                  68892+158*(s-609)
                else
                  69366+159*(s-612)
              else
                if s<618 then
                  if s<616 then
                    69843
                  else
                    70002+160*(s-616)
                else
                  if s<620 then
                    70322+160*(s-618)
                  else
                    70642+161*(s-620)
    else
      if s<726 then
        if s<674 then
          if s<648 then
            if s<635 then
              if s<628 then
                if s<625 then
                  70964+161*(s-622)
                else
                  71448+162*(s-625)
              else
                if s<631 then
                  71934+163*(s-628)
                else
                  if s<633 then
                    72423+163*(s-631)
                  else
                    72750+164*(s-633)
            else
              if s<641 then
                if s<638 then
                  if s<636 then
                    73078
                  else
                    73242+165*(s-636)
                else
                  73572+165*(s-638)
              else
                if s<644 then
                  74068+166*(s-641)
                else
                  74566+167*(s-644)
          else
            if s<661 then
              if s<654 then
                if s<651 then
                  75234+168*(s-648)
                else
                  if s<652 then
                    75738
                  else
                    75906+169*(s-652)
              else
                if s<657 then
                  76244+169*(s-654)
                else
                  76752+170*(s-657)
            else
              if s<667 then
                if s<664 then
                  77433+171*(s-661)
                else
                  77946+172*(s-664)
              else
                if s<670 then
                  if s<668 then
                    78462
                  else
                    78634+173*(s-668)
                else
                  if s<672 then
                    78980+173*(s-670)
                  else
                    79326+174*(s-672)
        else
          if s<700 then
            if s<687 then
              if s<680 then
                if s<677 then
                  79674+174*(s-674)
                else
                  80197+175*(s-677)
              else
                if s<683 then
                  80722+176*(s-680)
                else
                  if s<685 then
                    81250+176*(s-683)
                  else
                    81603+177*(s-685)
            else
              if s<693 then
                if s<690 then
                  if s<688 then
                    81957
                  else
                    82134+178*(s-688)
                else
                  82490+178*(s-690)
              else
                if s<696 then
                  83025+179*(s-693)
                else
                  83562+180*(s-696)
          else
            if s<713 then
              if s<706 then
                if s<703 then
                  84282+181*(s-700)
                else
                  if s<704 then
                    84825
                  else
                    85006+182*(s-704)
              else
                if s<709 then
                  85370+182*(s-706)
                else
                  85917+183*(s-709)
            else
              if s<719 then
                if s<716 then
                  86650+184*(s-713)
                else
                  87202+185*(s-716)
              else
                if s<722 then
                  if s<720 then
                    87757
                  else
                    87942+186*(s-720)
                else
                  if s<724 then
                    88318+205*(s-722)
                  else
                    88729+206*(s-724)
      else
        if s<778 then
          if s<752 then
            if s<739 then
              if s<732 then
                if s<729 then
                  89141+206*(s-726)
                else
                  89760+207*(s-729)
              else
                if s<735 then
                  90381+208*(s-732)
                else
                  if s<737 then
                    91005+208*(s-735)
                  else
                    91421+209*(s-737)
            else
              if s<745 then
                if s<742 then
                  if s<740 then
                    91839
                  else
                    92048+210*(s-740)
                else
                  92467+210*(s-742)
              else
                if s<748 then
                  if s<746 then
                    93098
                  else
                    93308+211*(s-746)
                else
                  if s<750 then
                    93730+211*(s-748)
                  else
                    94153+212*(s-750)
          else
            if s<765 then
              if s<758 then
                if s<755 then
                  if s<753 then
                    94576
                  else
                    94789+212*(s-753)
                else
                  if s<756 then
                    95214
                  else
                    95426+214*(s-756)
              else
                if s<761 then
                  if s<759 then
                    95853
                  else
                    96066+214*(s-759)
                else
                  if s<763 then
                    96494+214*(s-761)
                  else
                    96923+215*(s-763)
            else
              if s<771 then
                if s<768 then
                  97353+215*(s-765)
                else
                  if s<769 then
                    97999
                  else
                    98214+217*(s-769)
              else
                if s<774 then
                  if s<772 then
                    98647
                  else
                    98863+217*(s-772)
                else
                  if s<776 then
                    99297+217*(s-774)
                  else
                    99732+217*(s-776)
        else
          if s<804 then
            if s<791 then
              if s<784 then
                if s<781 then
                  if s<779 then
                    100167
                  else
                    100386+218*(s-779)
                else
                  100822+219*(s-781)
              else
                if s<787 then
                  if s<785 then
                    101480
                  else
                    101699+220*(s-785)
                else
                  if s<789 then
                    102139+220*(s-787)
                  else
                    102579+221*(s-789)
            else
              if s<797 then
                if s<794 then
                  103021+221*(s-791)
                else
                  103685+222*(s-794)
              else
                if s<800 then
                  if s<798 then
                    104351
                  else
                    104574+222*(s-798)
                else
                  if s<802 then
                    105019+224*(s-800)
                  else
                    105466+224*(s-802)
          else
            if s<817 then
              if s<810 then
                if s<807 then
                  if s<805 then
                    105913
                  else
                    106138+224*(s-805)
                else
                  106586+225*(s-807)
              else
                if s<813 then
                  107261+226*(s-810)
                else
                  if s<815 then
                    107939+226*(s-813)
                  else
                    108391+227*(s-815)
            else
              if s<823 then
                if s<820 then
                  108845+227*(s-817)
                else
                  if s<821 then
                    109527
                  else
                    109754+228*(s-821)
              else
                if s<826 then
                  if s<824 then
                    110211
                  else
                    110439+229*(s-824)
                else
                  if s<828 then
                    110897+229*(s-826)
                  else
                    111355+230*(s-828)

private theorem slice_0 :
    FiniteBooleanRows.slice 830 32 (row 104 values) 0=true := by decide +kernel

private theorem slice_1 :
    FiniteBooleanRows.slice 830 32 (row 104 values) 1=true := by decide +kernel

private theorem slice_2 :
    FiniteBooleanRows.slice 830 32 (row 104 values) 2=true := by decide +kernel

private theorem slice_3 :
    FiniteBooleanRows.slice 830 32 (row 104 values) 3=true := by decide +kernel

private theorem slice_4 :
    FiniteBooleanRows.slice 830 32 (row 104 values) 4=true := by decide +kernel

private theorem slice_5 :
    FiniteBooleanRows.slice 830 32 (row 104 values) 5=true := by decide +kernel

private theorem slice_6 :
    FiniteBooleanRows.slice 830 32 (row 104 values) 6=true := by decide +kernel

private theorem slice_7 :
    FiniteBooleanRows.slice 830 32 (row 104 values) 7=true := by decide +kernel

private theorem slice_8 :
    FiniteBooleanRows.slice 830 32 (row 104 values) 8=true := by decide +kernel

private theorem slice_9 :
    FiniteBooleanRows.slice 830 32 (row 104 values) 9=true := by decide +kernel

private theorem slice_10 :
    FiniteBooleanRows.slice 830 32 (row 104 values) 10=true := by decide +kernel

private theorem slice_11 :
    FiniteBooleanRows.slice 830 32 (row 104 values) 11=true := by decide +kernel

private theorem slice_12 :
    FiniteBooleanRows.slice 830 32 (row 104 values) 12=true := by decide +kernel

private theorem slice_13 :
    FiniteBooleanRows.slice 830 32 (row 104 values) 13=true := by decide +kernel

private theorem slice_14 :
    FiniteBooleanRows.slice 830 32 (row 104 values) 14=true := by decide +kernel

private theorem slice_15 :
    FiniteBooleanRows.slice 830 32 (row 104 values) 15=true := by decide +kernel

private theorem slice_16 :
    FiniteBooleanRows.slice 830 32 (row 104 values) 16=true := by decide +kernel

private theorem slice_17 :
    FiniteBooleanRows.slice 830 32 (row 104 values) 17=true := by decide +kernel

private theorem slice_18 :
    FiniteBooleanRows.slice 830 32 (row 104 values) 18=true := by decide +kernel

private theorem slice_19 :
    FiniteBooleanRows.slice 830 32 (row 104 values) 19=true := by decide +kernel

private theorem slice_20 :
    FiniteBooleanRows.slice 830 32 (row 104 values) 20=true := by decide +kernel

private theorem slice_21 :
    FiniteBooleanRows.slice 830 32 (row 104 values) 21=true := by decide +kernel

private theorem slice_22 :
    FiniteBooleanRows.slice 830 32 (row 104 values) 22=true := by decide +kernel

private theorem slice_23 :
    FiniteBooleanRows.slice 830 32 (row 104 values) 23=true := by decide +kernel

private theorem slice_24 :
    FiniteBooleanRows.slice 830 32 (row 104 values) 24=true := by decide +kernel

private theorem slice_25 :
    FiniteBooleanRows.slice 830 32 (row 104 values) 25=true := by decide +kernel

private theorem rows : (List.range (order 104+1)).all (row 104 values)=true := by
  apply FiniteBooleanRows.of_slices (width := 32) (by decide)
  intro i within
  change i<26 at within
  have possible : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14
    ∨ i=15 ∨ i=16 ∨ i=17 ∨ i=18 ∨ i=19 ∨ i=20 ∨ i=21 ∨ i=22 ∨ i=23 ∨ i=24 ∨ i=25 := by omega
  rcases possible with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

theorem profile : Nonempty (Profile 104) :=
  profile_from_rows 104 values rows (by decide +kernel)

#print axioms profile

end Erdos556External.Even47ProfileData104
