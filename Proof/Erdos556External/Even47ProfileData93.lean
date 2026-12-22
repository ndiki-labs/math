module
import all Erdos556External.Even47ProfileWitness
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini. Private profile certificate for the half-length 93. -/
namespace Erdos556External.Even47ProfileData93

open Erdos556External.Even47Numerics
open Erdos556External.Even47ProfileWitness
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def values (s : Nat) : Nat :=
  if s<371 then
    if s<185 then
      if s<92 then
        if s<46 then
          if s<23 then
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
              if s<17 then
                if s<14 then
                  if s<12 then
                    55
                  else
                    66+12*(s-12)
                else
                  if s<15 then
                    91
                  else
                    105+15*(s-15)
              else
                if s<20 then
                  if s<18 then
                    136
                  else
                    153+18*(s-18)
                else
                  if s<21 then
                    190
                  else
                    210+21*(s-21)
          else
            if s<34 then
              if s<28 then
                if s<25 then
                  253+23*(s-23)
                else
                  if s<26 then
                    300
                  else
                    325+26*(s-26)
              else
                if s<31 then
                  if s<29 then
                    378
                  else
                    406+29*(s-29)
                else
                  if s<32 then
                    465
                  else
                    496+32*(s-32)
            else
              if s<40 then
                if s<37 then
                  if s<35 then
                    561
                  else
                    595+35*(s-35)
                else
                  if s<38 then
                    666
                  else
                    703+38*(s-38)
              else
                if s<43 then
                  if s<41 then
                    780
                  else
                    820+41*(s-41)
                else
                  if s<44 then
                    903
                  else
                    946+44*(s-44)
        else
          if s<69 then
            if s<57 then
              if s<51 then
                if s<48 then
                  1035+46*(s-46)
                else
                  if s<49 then
                    1128
                  else
                    1176+49*(s-49)
              else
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
              if s<63 then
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
                if s<66 then
                  if s<64 then
                    1953
                  else
                    2016+64*(s-64)
                else
                  if s<67 then
                    2145
                  else
                    2211+67*(s-67)
          else
            if s<80 then
              if s<74 then
                if s<71 then
                  2346+69*(s-69)
                else
                  if s<72 then
                    2485
                  else
                    2556+72*(s-72)
              else
                if s<77 then
                  if s<75 then
                    2701
                  else
                    2775+75*(s-75)
                else
                  if s<78 then
                    2926
                  else
                    3003+78*(s-78)
            else
              if s<86 then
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
                if s<89 then
                  if s<87 then
                    3655
                  else
                    3741+87*(s-87)
                else
                  if s<90 then
                    3916
                  else
                    4005+90*(s-90)
      else
        if s<138 then
          if s<115 then
            if s<103 then
              if s<97 then
                if s<94 then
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
                  if s<101 then
                    4950
                  else
                    5050+101*(s-101)
            else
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
                  if s<113 then
                    6216
                  else
                    6328+113*(s-113)
          else
            if s<126 then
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
              if s<132 then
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
          if s<161 then
            if s<149 then
              if s<143 then
                if s<140 then
                  9453+138*(s-138)
                else
                  if s<141 then
                    9730
                  else
                    9870+141*(s-141)
              else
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
              if s<155 then
                if s<152 then
                  if s<150 then
                    11026
                  else
                    11175+150*(s-150)
                else
                  if s<153 then
                    11476
                  else
                    11628+153*(s-153)
              else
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
            if s<173 then
              if s<167 then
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
              if s<179 then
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
                if s<182 then
                  if s<180 then
                    15931
                  else
                    16110+180*(s-180)
                else
                  if s<183 then
                    16471
                  else
                    16653+183*(s-183)
    else
      if s<278 then
        if s<231 then
          if s<208 then
            if s<196 then
              if s<190 then
                if s<187 then
                  17020+1*(s-185)
                else
                  if s<188 then
                    17023
                  else
                    17026+4*(s-188)
              else
                if s<193 then
                  if s<191 then
                    17035
                  else
                    17041+7*(s-191)
                else
                  if s<194 then
                    17056
                  else
                    17065+10*(s-194)
            else
              if s<202 then
                if s<199 then
                  if s<197 then
                    17086
                  else
                    17098+13*(s-197)
                else
                  if s<200 then
                    17125
                  else
                    17140+16*(s-200)
              else
                if s<205 then
                  if s<203 then
                    17173
                  else
                    17191+19*(s-203)
                else
                  if s<206 then
                    17230
                  else
                    17251+22*(s-206)
          else
            if s<219 then
              if s<213 then
                if s<210 then
                  17296+24*(s-208)
                else
                  if s<211 then
                    17345
                  else
                    17371+27*(s-211)
              else
                if s<216 then
                  if s<214 then
                    17426
                  else
                    17455+30*(s-214)
                else
                  if s<217 then
                    17516
                  else
                    17548+33*(s-217)
            else
              if s<225 then
                if s<222 then
                  if s<220 then
                    17615
                  else
                    17650+36*(s-220)
                else
                  if s<223 then
                    17723
                  else
                    17761+39*(s-223)
              else
                if s<228 then
                  if s<226 then
                    17840
                  else
                    17881+42*(s-226)
                else
                  if s<229 then
                    17966
                  else
                    18010+45*(s-229)
        else
          if s<254 then
            if s<242 then
              if s<236 then
                if s<233 then
                  18101+47*(s-231)
                else
                  if s<234 then
                    18196
                  else
                    18245+50*(s-234)
              else
                if s<239 then
                  if s<237 then
                    18346
                  else
                    18398+53*(s-237)
                else
                  if s<240 then
                    18505
                  else
                    18560+56*(s-240)
            else
              if s<248 then
                if s<245 then
                  if s<243 then
                    18673
                  else
                    18731+59*(s-243)
                else
                  if s<246 then
                    18850
                  else
                    18911+62*(s-246)
              else
                if s<251 then
                  if s<249 then
                    19036
                  else
                    19100+65*(s-249)
                else
                  if s<252 then
                    19231
                  else
                    19298+68*(s-252)
          else
            if s<266 then
              if s<260 then
                if s<257 then
                  if s<255 then
                    19435
                  else
                    19505+71*(s-255)
                else
                  if s<258 then
                    19648
                  else
                    19721+74*(s-258)
              else
                if s<263 then
                  if s<261 then
                    19870
                  else
                    19946+77*(s-261)
                else
                  if s<264 then
                    20101
                  else
                    20180+80*(s-264)
            else
              if s<272 then
                if s<269 then
                  if s<267 then
                    20341
                  else
                    20423+83*(s-267)
                else
                  if s<270 then
                    20590
                  else
                    20675+86*(s-270)
              else
                if s<275 then
                  if s<273 then
                    20848
                  else
                    20936+89*(s-273)
                else
                  if s<276 then
                    21115
                  else
                    21206+92*(s-276)
      else
        if s<324 then
          if s<301 then
            if s<289 then
              if s<283 then
                if s<280 then
                  21391+94*(s-278)
                else
                  if s<281 then
                    21580
                  else
                    21676+97*(s-281)
              else
                if s<286 then
                  if s<284 then
                    21871
                  else
                    21970+100*(s-284)
                else
                  if s<287 then
                    22171
                  else
                    22273+103*(s-287)
            else
              if s<295 then
                if s<292 then
                  if s<290 then
                    22480
                  else
                    22585+106*(s-290)
                else
                  if s<293 then
                    22798
                  else
                    22906+109*(s-293)
              else
                if s<298 then
                  if s<296 then
                    23125
                  else
                    23236+112*(s-296)
                else
                  if s<299 then
                    23461
                  else
                    23575+115*(s-299)
          else
            if s<312 then
              if s<306 then
                if s<303 then
                  23806+117*(s-301)
                else
                  if s<304 then
                    24041
                  else
                    24160+120*(s-304)
              else
                if s<309 then
                  if s<307 then
                    24401
                  else
                    24523+123*(s-307)
                else
                  if s<310 then
                    24770
                  else
                    24895+126*(s-310)
            else
              if s<318 then
                if s<315 then
                  if s<313 then
                    25148
                  else
                    25276+129*(s-313)
                else
                  if s<316 then
                    25535
                  else
                    25666+132*(s-316)
              else
                if s<321 then
                  if s<319 then
                    25931
                  else
                    26065+135*(s-319)
                else
                  if s<322 then
                    26336
                  else
                    26473+138*(s-322)
        else
          if s<347 then
            if s<335 then
              if s<329 then
                if s<326 then
                  26750+140*(s-324)
                else
                  if s<327 then
                    27031
                  else
                    27173+143*(s-327)
              else
                if s<332 then
                  if s<330 then
                    27460
                  else
                    27605+146*(s-330)
                else
                  if s<333 then
                    27898
                  else
                    28046+149*(s-333)
            else
              if s<341 then
                if s<338 then
                  if s<336 then
                    28345
                  else
                    28496+152*(s-336)
                else
                  if s<339 then
                    28801
                  else
                    28955+155*(s-339)
              else
                if s<344 then
                  if s<342 then
                    29266
                  else
                    29423+158*(s-342)
                else
                  if s<345 then
                    29740
                  else
                    29900+161*(s-345)
          else
            if s<359 then
              if s<353 then
                if s<350 then
                  if s<348 then
                    30223
                  else
                    30386+164*(s-348)
                else
                  if s<351 then
                    30715
                  else
                    30881+167*(s-351)
              else
                if s<356 then
                  if s<354 then
                    31216
                  else
                    31385+170*(s-354)
                else
                  if s<357 then
                    31726
                  else
                    31898+173*(s-357)
            else
              if s<365 then
                if s<362 then
                  if s<360 then
                    32245
                  else
                    32420+176*(s-360)
                else
                  if s<363 then
                    32773
                  else
                    32951+179*(s-363)
              else
                if s<368 then
                  if s<366 then
                    33310
                  else
                    33491+182*(s-366)
                else
                  if s<369 then
                    33856
                  else
                    34040+185*(s-369)
  else
    if s<556 then
      if s<463 then
        if s<417 then
          if s<394 then
            if s<382 then
              if s<376 then
                if s<373 then
                  34391+98*(s-371)
                else
                  34588+99*(s-373)
              else
                if s<379 then
                  34885+100*(s-376)
                else
                  if s<380 then
                    35185
                  else
                    35285+101*(s-380)
            else
              if s<388 then
                if s<385 then
                  35487+101*(s-382)
                else
                  35791+102*(s-385)
              else
                if s<391 then
                  36097+103*(s-388)
                else
                  if s<392 then
                    36406
                  else
                    36509+104*(s-392)
          else
            if s<405 then
              if s<399 then
                if s<396 then
                  36717+104*(s-394)
                else
                  36925+105*(s-396)
              else
                if s<402 then
                  if s<400 then
                    37240
                  else
                    37345+106*(s-400)
                else
                  37557+106*(s-402)
            else
              if s<411 then
                if s<408 then
                  37876+107*(s-405)
                else
                  38197+108*(s-408)
              else
                if s<414 then
                  if s<412 then
                    38521
                  else
                    38629+109*(s-412)
                else
                  38847+109*(s-414)
        else
          if s<440 then
            if s<428 then
              if s<422 then
                if s<419 then
                  39175+110*(s-417)
                else
                  if s<420 then
                    39395
                  else
                    39505+111*(s-420)
              else
                if s<425 then
                  39727+111*(s-422)
                else
                  40061+112*(s-425)
            else
              if s<434 then
                if s<431 then
                  40397+113*(s-428)
                else
                  if s<432 then
                    40736
                  else
                    40849+114*(s-432)
              else
                if s<437 then
                  41077+114*(s-434)
                else
                  41420+115*(s-437)
          else
            if s<451 then
              if s<445 then
                41765+116*(s-440)
              else
                if s<448 then
                  42346+117*(s-445)
                else
                  42697+118*(s-448)
            else
              if s<457 then
                if s<454 then
                  if s<452 then
                    43051
                  else
                    43169+119*(s-452)
                else
                  43407+119*(s-454)
              else
                if s<460 then
                  43765+120*(s-457)
                else
                  44125+121*(s-460)
      else
        if s<509 then
          if s<486 then
            if s<474 then
              if s<468 then
                if s<465 then
                  44488+121*(s-463)
                else
                  44731+122*(s-465)
              else
                if s<471 then
                  45097+123*(s-468)
                else
                  if s<472 then
                    45466
                  else
                    45589+124*(s-472)
            else
              if s<480 then
                if s<477 then
                  45837+124*(s-474)
                else
                  46210+125*(s-477)
              else
                if s<483 then
                  46585+126*(s-480)
                else
                  if s<484 then
                    46963
                  else
                    47089+127*(s-484)
          else
            if s<497 then
              if s<491 then
                if s<488 then
                  47343+127*(s-486)
                else
                  47597+128*(s-488)
              else
                if s<494 then
                  if s<492 then
                    47981
                  else
                    48109+129*(s-492)
                else
                  48367+129*(s-494)
            else
              if s<503 then
                if s<500 then
                  48755+130*(s-497)
                else
                  49145+131*(s-500)
              else
                if s<506 then
                  if s<504 then
                    49538
                  else
                    49669+132*(s-504)
                else
                  49933+132*(s-506)
        else
          if s<532 then
            if s<520 then
              if s<514 then
                if s<511 then
                  50330+133*(s-509)
                else
                  if s<512 then
                    50596
                  else
                    50729+134*(s-512)
              else
                if s<517 then
                  50997+134*(s-514)
                else
                  51400+135*(s-517)
            else
              if s<526 then
                if s<523 then
                  51805+136*(s-520)
                else
                  if s<524 then
                    52213
                  else
                    52349+137*(s-524)
              else
                if s<529 then
                  52623+137*(s-526)
                else
                  53035+138*(s-529)
          else
            if s<544 then
              if s<538 then
                if s<535 then
                  53449+139*(s-532)
                else
                  if s<536 then
                    53866
                  else
                    54005+140*(s-536)
              else
                if s<541 then
                  54285+140*(s-538)
                else
                  54706+141*(s-541)
            else
              if s<550 then
                if s<547 then
                  55129+142*(s-544)
                else
                  if s<548 then
                    55555
                  else
                    55697+143*(s-548)
              else
                if s<553 then
                  55983+143*(s-550)
                else
                  56413+144*(s-553)
    else
      if s<649 then
        if s<602 then
          if s<579 then
            if s<567 then
              if s<561 then
                56845+145*(s-556)
              else
                if s<564 then
                  57571+146*(s-561)
                else
                  58009+147*(s-564)
            else
              if s<573 then
                if s<570 then
                  if s<568 then
                    58450
                  else
                    58597+148*(s-568)
                else
                  58893+148*(s-570)
              else
                if s<576 then
                  59338+149*(s-573)
                else
                  59785+150*(s-576)
          else
            if s<590 then
              if s<584 then
                if s<581 then
                  60235+150*(s-579)
                else
                  60536+151*(s-581)
              else
                if s<587 then
                  60989+152*(s-584)
                else
                  if s<588 then
                    61445
                  else
                    61597+153*(s-588)
            else
              if s<596 then
                if s<593 then
                  61903+153*(s-590)
                else
                  62363+154*(s-593)
              else
                if s<599 then
                  62825+155*(s-596)
                else
                  if s<600 then
                    63290
                  else
                    63445+156*(s-600)
        else
          if s<625 then
            if s<613 then
              if s<607 then
                if s<604 then
                  63757+156*(s-602)
                else
                  64069+157*(s-604)
              else
                if s<610 then
                  if s<608 then
                    64540
                  else
                    64697+158*(s-608)
                else
                  65013+158*(s-610)
            else
              if s<619 then
                if s<616 then
                  65488+159*(s-613)
                else
                  65965+160*(s-616)
              else
                if s<622 then
                  if s<620 then
                    66445
                  else
                    66605+161*(s-620)
                else
                  66927+161*(s-622)
          else
            if s<637 then
              if s<631 then
                if s<628 then
                  67411+162*(s-625)
                else
                  67897+163*(s-628)
              else
                if s<634 then
                  if s<632 then
                    68386
                  else
                    68549+164*(s-632)
                else
                  68877+164*(s-634)
            else
              if s<643 then
                if s<640 then
                  69370+165*(s-637)
                else
                  69865+166*(s-640)
              else
                if s<646 then
                  if s<644 then
                    70363
                  else
                    70529+167*(s-644)
                else
                  70863+167*(s-646)
      else
        if s<695 then
          if s<672 then
            if s<660 then
              if s<654 then
                if s<651 then
                  71365+168*(s-649)
                else
                  if s<652 then
                    71701
                  else
                    71869+169*(s-652)
              else
                if s<657 then
                  72207+169*(s-654)
                else
                  if s<658 then
                    72715
                  else
                    72889+187*(s-658)
            else
              if s<666 then
                if s<663 then
                  73262+187*(s-660)
                else
                  if s<664 then
                    73824
                  else
                    74011+188*(s-664)
              else
                if s<669 then
                  if s<667 then
                    74387
                  else
                    74575+189*(s-667)
                else
                  74953+189*(s-669)
          else
            if s<683 then
              if s<677 then
                75520+190*(s-672)
              else
                if s<680 then
                  if s<678 then
                    76471
                  else
                    76661+191*(s-678)
                else
                  if s<681 then
                    77044
                  else
                    77235+192*(s-681)
            else
              if s<689 then
                if s<686 then
                  77619+192*(s-683)
                else
                  78196+193*(s-686)
              else
                78775+194*(s-689)
        else
          if s<718 then
            if s<706 then
              if s<700 then
                if s<697 then
                  79940+195*(s-695)
                else
                  if s<698 then
                    80330
                  else
                    80525+196*(s-698)
              else
                if s<703 then
                  80917+196*(s-700)
                else
                  81506+197*(s-703)
            else
              if s<712 then
                if s<709 then
                  if s<707 then
                    82097
                  else
                    82294+198*(s-707)
                else
                  82690+198*(s-709)
              else
                if s<715 then
                  83285+199*(s-712)
                else
                  if s<716 then
                    83882
                  else
                    84082+199*(s-716)
          else
            if s<730 then
              if s<724 then
                if s<721 then
                  if s<719 then
                    84481
                  else
                    84681+201*(s-719)
                else
                  if s<722 then
                    85083
                  else
                    85283+202*(s-722)
              else
                if s<727 then
                  if s<725 then
                    85686
                  else
                    85887+202*(s-725)
                else
                  if s<728 then
                    86291
                  else
                    86494+202*(s-728)
            else
              if s<736 then
                if s<733 then
                  86899+203*(s-730)
                else
                  87508+204*(s-733)
              else
                if s<739 then
                  if s<737 then
                    88120
                  else
                    88324+205*(s-737)
                else
                  88734+205*(s-739)

private theorem slice_0 :
    FiniteBooleanRows.slice 742 32 (row 93 values) 0=true := by decide +kernel

private theorem slice_1 :
    FiniteBooleanRows.slice 742 32 (row 93 values) 1=true := by decide +kernel

private theorem slice_2 :
    FiniteBooleanRows.slice 742 32 (row 93 values) 2=true := by decide +kernel

private theorem slice_3 :
    FiniteBooleanRows.slice 742 32 (row 93 values) 3=true := by decide +kernel

private theorem slice_4 :
    FiniteBooleanRows.slice 742 32 (row 93 values) 4=true := by decide +kernel

private theorem slice_5 :
    FiniteBooleanRows.slice 742 32 (row 93 values) 5=true := by decide +kernel

private theorem slice_6 :
    FiniteBooleanRows.slice 742 32 (row 93 values) 6=true := by decide +kernel

private theorem slice_7 :
    FiniteBooleanRows.slice 742 32 (row 93 values) 7=true := by decide +kernel

private theorem slice_8 :
    FiniteBooleanRows.slice 742 32 (row 93 values) 8=true := by decide +kernel

private theorem slice_9 :
    FiniteBooleanRows.slice 742 32 (row 93 values) 9=true := by decide +kernel

private theorem slice_10 :
    FiniteBooleanRows.slice 742 32 (row 93 values) 10=true := by decide +kernel

private theorem slice_11 :
    FiniteBooleanRows.slice 742 32 (row 93 values) 11=true := by decide +kernel

private theorem slice_12 :
    FiniteBooleanRows.slice 742 32 (row 93 values) 12=true := by decide +kernel

private theorem slice_13 :
    FiniteBooleanRows.slice 742 32 (row 93 values) 13=true := by decide +kernel

private theorem slice_14 :
    FiniteBooleanRows.slice 742 32 (row 93 values) 14=true := by decide +kernel

private theorem slice_15 :
    FiniteBooleanRows.slice 742 32 (row 93 values) 15=true := by decide +kernel

private theorem slice_16 :
    FiniteBooleanRows.slice 742 32 (row 93 values) 16=true := by decide +kernel

private theorem slice_17 :
    FiniteBooleanRows.slice 742 32 (row 93 values) 17=true := by decide +kernel

private theorem slice_18 :
    FiniteBooleanRows.slice 742 32 (row 93 values) 18=true := by decide +kernel

private theorem slice_19 :
    FiniteBooleanRows.slice 742 32 (row 93 values) 19=true := by decide +kernel

private theorem slice_20 :
    FiniteBooleanRows.slice 742 32 (row 93 values) 20=true := by decide +kernel

private theorem slice_21 :
    FiniteBooleanRows.slice 742 32 (row 93 values) 21=true := by decide +kernel

private theorem slice_22 :
    FiniteBooleanRows.slice 742 32 (row 93 values) 22=true := by decide +kernel

private theorem slice_23 :
    FiniteBooleanRows.slice 742 32 (row 93 values) 23=true := by decide +kernel

private theorem rows : (List.range (order 93+1)).all (row 93 values)=true := by
  apply FiniteBooleanRows.of_slices (width := 32) (by decide)
  intro i within
  change i<24 at within
  have possible : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14
    ∨ i=15 ∨ i=16 ∨ i=17 ∨ i=18 ∨ i=19 ∨ i=20 ∨ i=21 ∨ i=22 ∨ i=23 := by omega
  rcases possible with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

theorem profile : Nonempty (Profile 93) :=
  profile_from_rows 93 values rows (by decide +kernel)

#print axioms profile

end Erdos556External.Even47ProfileData93
