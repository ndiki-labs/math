module
import all Erdos556External.Even47ProfileWitness
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini. Private profile certificate for the half-length 101. -/
namespace Erdos556External.Even47ProfileData101

open Erdos556External.Even47Numerics
open Erdos556External.Even47ProfileWitness
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def values (s : Nat) : Nat :=
  if s<403 then
    if s<201 then
      if s<100 then
        if s<50 then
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
            if s<37 then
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
                  if s<35 then
                    561
                  else
                    595+35*(s-35)
            else
              if s<43 then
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
                if s<46 then
                  if s<44 then
                    903
                  else
                    946+44*(s-44)
                else
                  if s<48 then
                    1035+46*(s-46)
                  else
                    1128+48*(s-48)
        else
          if s<75 then
            if s<62 then
              if s<56 then
                if s<53 then
                  if s<51 then
                    1225
                  else
                    1275+51*(s-51)
                else
                  if s<54 then
                    1378
                  else
                    1431+54*(s-54)
              else
                if s<59 then
                  if s<57 then
                    1540
                  else
                    1596+57*(s-57)
                else
                  if s<60 then
                    1711
                  else
                    1770+60*(s-60)
            else
              if s<68 then
                if s<65 then
                  if s<63 then
                    1891
                  else
                    1953+63*(s-63)
                else
                  if s<66 then
                    2080
                  else
                    2145+66*(s-66)
              else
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
            if s<87 then
              if s<81 then
                if s<78 then
                  if s<76 then
                    2775
                  else
                    2850+76*(s-76)
                else
                  if s<79 then
                    3003
                  else
                    3081+79*(s-79)
              else
                if s<84 then
                  if s<82 then
                    3240
                  else
                    3321+82*(s-82)
                else
                  if s<85 then
                    3486
                  else
                    3570+85*(s-85)
            else
              if s<93 then
                if s<90 then
                  if s<88 then
                    3741
                  else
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
                  if s<98 then
                    4560+96*(s-96)
                  else
                    4753+98*(s-98)
      else
        if s<150 then
          if s<125 then
            if s<112 then
              if s<106 then
                if s<103 then
                  if s<101 then
                    4950
                  else
                    5050+101*(s-101)
                else
                  if s<104 then
                    5253
                  else
                    5356+104*(s-104)
              else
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
              if s<118 then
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
                if s<121 then
                  if s<119 then
                    6903
                  else
                    7021+119*(s-119)
                else
                  if s<123 then
                    7260+121*(s-121)
                  else
                    7503+123*(s-123)
          else
            if s<137 then
              if s<131 then
                if s<128 then
                  if s<126 then
                    7750
                  else
                    7875+126*(s-126)
                else
                  if s<129 then
                    8128
                  else
                    8256+129*(s-129)
              else
                if s<134 then
                  if s<132 then
                    8515
                  else
                    8646+132*(s-132)
                else
                  if s<135 then
                    8911
                  else
                    9045+135*(s-135)
            else
              if s<143 then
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
                if s<146 then
                  if s<144 then
                    10153
                  else
                    10296+144*(s-144)
                else
                  if s<148 then
                    10585+146*(s-146)
                  else
                    10878+148*(s-148)
        else
          if s<175 then
            if s<162 then
              if s<156 then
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
              if s<168 then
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
                if s<171 then
                  if s<169 then
                    14028
                  else
                    14196+169*(s-169)
                else
                  if s<173 then
                    14535+171*(s-171)
                  else
                    14878+173*(s-173)
          else
            if s<188 then
              if s<181 then
                if s<178 then
                  if s<176 then
                    15225
                  else
                    15400+176*(s-176)
                else
                  if s<179 then
                    15753
                  else
                    15931+179*(s-179)
              else
                if s<184 then
                  if s<182 then
                    16290
                  else
                    16471+182*(s-182)
                else
                  if s<186 then
                    16836+184*(s-184)
                  else
                    17205+186*(s-186)
            else
              if s<194 then
                if s<191 then
                  if s<189 then
                    17578
                  else
                    17766+189*(s-189)
                else
                  if s<192 then
                    18145
                  else
                    18336+192*(s-192)
              else
                if s<197 then
                  if s<195 then
                    18721
                  else
                    18915+195*(s-195)
                else
                  if s<199 then
                    19306+197*(s-197)
                  else
                    19701+199*(s-199)
    else
      if s<302 then
        if s<251 then
          if s<226 then
            if s<213 then
              if s<207 then
                if s<204 then
                  if s<202 then
                    20100
                  else
                    20101+2*(s-202)
                else
                  if s<205 then
                    20106
                  else
                    20110+5*(s-205)
              else
                if s<210 then
                  if s<208 then
                    20121
                  else
                    20128+8*(s-208)
                else
                  if s<211 then
                    20145
                  else
                    20155+11*(s-211)
            else
              if s<219 then
                if s<216 then
                  if s<214 then
                    20178
                  else
                    20191+14*(s-214)
                else
                  if s<217 then
                    20220
                  else
                    20236+17*(s-217)
              else
                if s<222 then
                  if s<220 then
                    20271
                  else
                    20290+20*(s-220)
                else
                  if s<224 then
                    20331+22*(s-222)
                  else
                    20376+24*(s-224)
          else
            if s<238 then
              if s<232 then
                if s<229 then
                  if s<227 then
                    20425
                  else
                    20451+27*(s-227)
                else
                  if s<230 then
                    20506
                  else
                    20535+30*(s-230)
              else
                if s<235 then
                  if s<233 then
                    20596
                  else
                    20628+33*(s-233)
                else
                  if s<236 then
                    20695
                  else
                    20730+36*(s-236)
            else
              if s<244 then
                if s<241 then
                  if s<239 then
                    20803
                  else
                    20841+39*(s-239)
                else
                  if s<242 then
                    20920
                  else
                    20961+42*(s-242)
              else
                if s<247 then
                  if s<245 then
                    21046
                  else
                    21090+45*(s-245)
                else
                  if s<249 then
                    21181+47*(s-247)
                  else
                    21276+49*(s-249)
        else
          if s<276 then
            if s<263 then
              if s<257 then
                if s<254 then
                  if s<252 then
                    21375
                  else
                    21426+52*(s-252)
                else
                  if s<255 then
                    21531
                  else
                    21585+55*(s-255)
              else
                if s<260 then
                  if s<258 then
                    21696
                  else
                    21753+58*(s-258)
                else
                  if s<261 then
                    21870
                  else
                    21930+61*(s-261)
            else
              if s<269 then
                if s<266 then
                  if s<264 then
                    22053
                  else
                    22116+64*(s-264)
                else
                  if s<267 then
                    22245
                  else
                    22311+67*(s-267)
              else
                if s<272 then
                  if s<270 then
                    22446
                  else
                    22515+70*(s-270)
                else
                  if s<274 then
                    22656+72*(s-272)
                  else
                    22801+74*(s-274)
          else
            if s<289 then
              if s<282 then
                if s<279 then
                  if s<277 then
                    22950
                  else
                    23026+77*(s-277)
                else
                  if s<280 then
                    23181
                  else
                    23260+80*(s-280)
              else
                if s<285 then
                  if s<283 then
                    23421
                  else
                    23503+83*(s-283)
                else
                  if s<287 then
                    23670+85*(s-285)
                  else
                    23841+87*(s-287)
            else
              if s<295 then
                if s<292 then
                  if s<290 then
                    24016
                  else
                    24105+90*(s-290)
                else
                  if s<293 then
                    24286
                  else
                    24378+93*(s-293)
              else
                if s<298 then
                  if s<296 then
                    24565
                  else
                    24660+96*(s-296)
                else
                  if s<300 then
                    24853+98*(s-298)
                  else
                    25050+100*(s-300)
      else
        if s<352 then
          if s<327 then
            if s<314 then
              if s<308 then
                if s<305 then
                  if s<303 then
                    25251
                  else
                    25353+103*(s-303)
                else
                  if s<306 then
                    25560
                  else
                    25665+106*(s-306)
              else
                if s<311 then
                  if s<309 then
                    25878
                  else
                    25986+109*(s-309)
                else
                  if s<312 then
                    26205
                  else
                    26316+112*(s-312)
            else
              if s<320 then
                if s<317 then
                  if s<315 then
                    26541
                  else
                    26655+115*(s-315)
                else
                  if s<318 then
                    26886
                  else
                    27003+118*(s-318)
              else
                if s<323 then
                  if s<321 then
                    27240
                  else
                    27360+121*(s-321)
                else
                  if s<325 then
                    27603+123*(s-323)
                  else
                    27850+125*(s-325)
          else
            if s<339 then
              if s<333 then
                if s<330 then
                  if s<328 then
                    28101
                  else
                    28228+128*(s-328)
                else
                  if s<331 then
                    28485
                  else
                    28615+131*(s-331)
              else
                if s<336 then
                  if s<334 then
                    28878
                  else
                    29011+134*(s-334)
                else
                  if s<337 then
                    29280
                  else
                    29416+137*(s-337)
            else
              if s<345 then
                if s<342 then
                  if s<340 then
                    29691
                  else
                    29830+140*(s-340)
                else
                  if s<343 then
                    30111
                  else
                    30253+143*(s-343)
              else
                if s<348 then
                  if s<346 then
                    30540
                  else
                    30685+146*(s-346)
                else
                  if s<350 then
                    30978+148*(s-348)
                  else
                    31275+150*(s-350)
        else
          if s<377 then
            if s<364 then
              if s<358 then
                if s<355 then
                  if s<353 then
                    31576
                  else
                    31728+153*(s-353)
                else
                  if s<356 then
                    32035
                  else
                    32190+156*(s-356)
              else
                if s<361 then
                  if s<359 then
                    32503
                  else
                    32661+159*(s-359)
                else
                  if s<362 then
                    32980
                  else
                    33141+162*(s-362)
            else
              if s<370 then
                if s<367 then
                  if s<365 then
                    33466
                  else
                    33630+165*(s-365)
                else
                  if s<368 then
                    33961
                  else
                    34128+168*(s-368)
              else
                if s<373 then
                  if s<371 then
                    34465
                  else
                    34635+171*(s-371)
                else
                  if s<375 then
                    34978+173*(s-373)
                  else
                    35325+175*(s-375)
          else
            if s<390 then
              if s<383 then
                if s<380 then
                  if s<378 then
                    35676
                  else
                    35853+178*(s-378)
                else
                  if s<381 then
                    36210
                  else
                    36390+181*(s-381)
              else
                if s<386 then
                  if s<384 then
                    36753
                  else
                    36936+184*(s-384)
                else
                  if s<388 then
                    37305+186*(s-386)
                  else
                    37678+188*(s-388)
            else
              if s<396 then
                if s<393 then
                  if s<391 then
                    38055
                  else
                    38245+191*(s-391)
                else
                  if s<394 then
                    38628
                  else
                    38821+194*(s-394)
              else
                if s<399 then
                  if s<397 then
                    39210
                  else
                    39406+197*(s-397)
                else
                  if s<401 then
                    39801+199*(s-399)
                  else
                    40200+201*(s-401)
  else
    if s<604 then
      if s<503 then
        if s<453 then
          if s<428 then
            if s<415 then
              if s<409 then
                if s<406 then
                  if s<404 then
                    40551
                  else
                    40657+107*(s-404)
                else
                  40871+107*(s-406)
              else
                if s<412 then
                  41193+108*(s-409)
                else
                  41517+109*(s-412)
            else
              if s<421 then
                if s<418 then
                  if s<416 then
                    41844
                  else
                    41953+110*(s-416)
                else
                  42173+110*(s-418)
              else
                if s<424 then
                  42504+111*(s-421)
                else
                  42837+112*(s-424)
          else
            if s<440 then
              if s<434 then
                if s<431 then
                  43285+113*(s-428)
                else
                  if s<432 then
                    43624
                  else
                    43737+114*(s-432)
              else
                if s<437 then
                  43965+114*(s-434)
                else
                  44308+115*(s-437)
            else
              if s<446 then
                if s<443 then
                  44653+116*(s-440)
                else
                  if s<444 then
                    45001
                  else
                    45117+117*(s-444)
              else
                if s<449 then
                  45351+117*(s-446)
                else
                  45703+118*(s-449)
        else
          if s<478 then
            if s<465 then
              if s<459 then
                if s<456 then
                  46176+119*(s-453)
                else
                  46533+120*(s-456)
              else
                if s<462 then
                  if s<460 then
                    46893
                  else
                    47013+121*(s-460)
                else
                  47255+121*(s-462)
            else
              if s<471 then
                if s<468 then
                  47619+122*(s-465)
                else
                  47985+123*(s-468)
              else
                if s<474 then
                  if s<472 then
                    48354
                  else
                    48477+124*(s-472)
                else
                  if s<476 then
                    48725+124*(s-474)
                  else
                    48973+125*(s-476)
          else
            if s<490 then
              if s<484 then
                if s<481 then
                  49223+125*(s-478)
                else
                  49599+126*(s-481)
              else
                if s<487 then
                  49977+127*(s-484)
                else
                  if s<488 then
                    50358
                  else
                    50485+128*(s-488)
            else
              if s<496 then
                if s<493 then
                  50741+128*(s-490)
                else
                  51126+129*(s-493)
              else
                if s<499 then
                  51513+130*(s-496)
                else
                  if s<501 then
                    51903+130*(s-499)
                  else
                    52164+131*(s-501)
      else
        if s<553 then
          if s<528 then
            if s<515 then
              if s<509 then
                if s<506 then
                  if s<504 then
                    52426
                  else
                    52557+132*(s-504)
                else
                  52821+132*(s-506)
              else
                if s<512 then
                  53218+133*(s-509)
                else
                  53617+134*(s-512)
            else
              if s<521 then
                if s<518 then
                  if s<516 then
                    54019
                  else
                    54153+135*(s-516)
                else
                  54423+135*(s-518)
              else
                if s<524 then
                  54829+136*(s-521)
                else
                  55237+137*(s-524)
          else
            if s<540 then
              if s<534 then
                if s<531 then
                  55785+138*(s-528)
                else
                  if s<532 then
                    56199
                  else
                    56337+139*(s-532)
              else
                if s<537 then
                  56615+139*(s-534)
                else
                  57033+140*(s-537)
            else
              if s<546 then
                if s<543 then
                  57453+141*(s-540)
                else
                  if s<544 then
                    57876
                  else
                    58017+142*(s-544)
              else
                if s<549 then
                  58301+142*(s-546)
                else
                  58728+143*(s-549)
        else
          if s<578 then
            if s<565 then
              if s<559 then
                if s<556 then
                  59301+144*(s-553)
                else
                  59733+145*(s-556)
              else
                if s<562 then
                  if s<560 then
                    60168
                  else
                    60313+146*(s-560)
                else
                  60605+146*(s-562)
            else
              if s<571 then
                if s<568 then
                  61044+147*(s-565)
                else
                  61485+148*(s-568)
              else
                if s<574 then
                  if s<572 then
                    61929
                  else
                    62077+149*(s-572)
                else
                  if s<576 then
                    62375+149*(s-574)
                  else
                    62673+150*(s-576)
          else
            if s<591 then
              if s<584 then
                if s<581 then
                  62973+150*(s-578)
                else
                  63424+151*(s-581)
              else
                if s<587 then
                  63877+152*(s-584)
                else
                  if s<589 then
                    64333+152*(s-587)
                  else
                    64638+153*(s-589)
            else
              if s<597 then
                if s<594 then
                  if s<592 then
                    64944
                  else
                    65097+154*(s-592)
                else
                  65405+154*(s-594)
              else
                if s<600 then
                  65868+155*(s-597)
                else
                  66333+156*(s-600)
    else
      if s<705 then
        if s<654 then
          if s<629 then
            if s<616 then
              if s<610 then
                if s<607 then
                  66957+157*(s-604)
                else
                  if s<608 then
                    67428
                  else
                    67585+158*(s-608)
              else
                if s<613 then
                  67901+158*(s-610)
                else
                  68376+159*(s-613)
            else
              if s<622 then
                if s<619 then
                  68853+160*(s-616)
                else
                  if s<620 then
                    69333
                  else
                    69493+161*(s-620)
              else
                if s<625 then
                  69815+161*(s-622)
                else
                  70299+162*(s-625)
          else
            if s<641 then
              if s<635 then
                if s<632 then
                  70948+163*(s-629)
                else
                  71437+164*(s-632)
              else
                if s<638 then
                  if s<636 then
                    71929
                  else
                    72093+165*(s-636)
                else
                  72423+165*(s-638)
            else
              if s<647 then
                if s<644 then
                  72919+166*(s-641)
                else
                  73417+167*(s-644)
              else
                if s<650 then
                  if s<648 then
                    73918
                  else
                    74085+168*(s-648)
                else
                  if s<652 then
                    74421+168*(s-650)
                  else
                    74757+169*(s-652)
        else
          if s<679 then
            if s<666 then
              if s<660 then
                if s<657 then
                  75095+169*(s-654)
                else
                  75603+170*(s-657)
              else
                if s<663 then
                  76113+171*(s-660)
                else
                  if s<664 then
                    76626
                  else
                    76797+172*(s-664)
            else
              if s<672 then
                if s<669 then
                  77141+172*(s-666)
                else
                  77658+173*(s-669)
              else
                if s<675 then
                  78177+174*(s-672)
                else
                  if s<677 then
                    78699+174*(s-675)
                  else
                    79048+175*(s-677)
          else
            if s<692 then
              if s<685 then
                if s<682 then
                  if s<680 then
                    79398
                  else
                    79573+176*(s-680)
                else
                  79925+176*(s-682)
              else
                if s<688 then
                  80454+177*(s-685)
                else
                  80985+178*(s-688)
            else
              if s<698 then
                if s<695 then
                  81697+179*(s-692)
                else
                  if s<696 then
                    82234
                  else
                    82413+180*(s-696)
              else
                if s<701 then
                  82773+180*(s-698)
                else
                  83314+181*(s-701)
      else
        if s<755 then
          if s<730 then
            if s<717 then
              if s<711 then
                if s<708 then
                  if s<706 then
                    84054
                  else
                    84255+200*(s-706)
                else
                  84656+201*(s-708)
              else
                if s<714 then
                  85259+202*(s-711)
                else
                  if s<715 then
                    85865
                  else
                    86067+203*(s-715)
            else
              if s<723 then
                if s<720 then
                  86473+203*(s-717)
                else
                  87082+204*(s-720)
              else
                if s<726 then
                  if s<724 then
                    87694
                  else
                    87898+205*(s-724)
                else
                  if s<728 then
                    88308+205*(s-726)
                  else
                    88718+206*(s-728)
          else
            if s<742 then
              if s<736 then
                if s<733 then
                  if s<731 then
                    89129
                  else
                    89335+207*(s-731)
                else
                  89748+207*(s-733)
              else
                if s<739 then
                  if s<737 then
                    90369
                  else
                    90576+208*(s-737)
                else
                  90992+208*(s-739)
            else
              if s<748 then
                if s<745 then
                  91616+209*(s-742)
                else
                  if s<746 then
                    92243
                  else
                    92453+209*(s-746)
              else
                if s<751 then
                  if s<749 then
                    92872
                  else
                    93082+211*(s-749)
                else
                  93503+211*(s-751)
        else
          if s<780 then
            if s<767 then
              if s<761 then
                if s<758 then
                  94348+212*(s-755)
                else
                  if s<759 then
                    94984
                  else
                    95196+213*(s-759)
              else
                if s<764 then
                  95622+213*(s-761)
                else
                  if s<765 then
                    96262
                  else
                    96475+214*(s-765)
            else
              if s<773 then
                if s<770 then
                  if s<768 then
                    96904
                  else
                    97118+215*(s-768)
                else
                  97548+215*(s-770)
              else
                if s<776 then
                  98194+216*(s-773)
                else
                  if s<778 then
                    98842+217*(s-776)
                  else
                    99275+217*(s-778)
          else
            if s<793 then
              if s<786 then
                if s<783 then
                  if s<781 then
                    99710
                  else
                    99927+218*(s-781)
                else
                  100363+218*(s-783)
              else
                if s<789 then
                  101018+219*(s-786)
                else
                  if s<791 then
                    101675+220*(s-789)
                  else
                    102114+220*(s-791)
            else
              if s<799 then
                if s<796 then
                  if s<794 then
                    102555
                  else
                    102775+221*(s-794)
                else
                  103217+221*(s-796)
              else
                if s<802 then
                  if s<800 then
                    103881
                  else
                    104102+222*(s-800)
                else
                  if s<804 then
                    104547+222*(s-802)
                  else
                    104992+223*(s-804)

private theorem slice_0 :
    FiniteBooleanRows.slice 806 32 (row 101 values) 0=true := by decide +kernel

private theorem slice_1 :
    FiniteBooleanRows.slice 806 32 (row 101 values) 1=true := by decide +kernel

private theorem slice_2 :
    FiniteBooleanRows.slice 806 32 (row 101 values) 2=true := by decide +kernel

private theorem slice_3 :
    FiniteBooleanRows.slice 806 32 (row 101 values) 3=true := by decide +kernel

private theorem slice_4 :
    FiniteBooleanRows.slice 806 32 (row 101 values) 4=true := by decide +kernel

private theorem slice_5 :
    FiniteBooleanRows.slice 806 32 (row 101 values) 5=true := by decide +kernel

private theorem slice_6 :
    FiniteBooleanRows.slice 806 32 (row 101 values) 6=true := by decide +kernel

private theorem slice_7 :
    FiniteBooleanRows.slice 806 32 (row 101 values) 7=true := by decide +kernel

private theorem slice_8 :
    FiniteBooleanRows.slice 806 32 (row 101 values) 8=true := by decide +kernel

private theorem slice_9 :
    FiniteBooleanRows.slice 806 32 (row 101 values) 9=true := by decide +kernel

private theorem slice_10 :
    FiniteBooleanRows.slice 806 32 (row 101 values) 10=true := by decide +kernel

private theorem slice_11 :
    FiniteBooleanRows.slice 806 32 (row 101 values) 11=true := by decide +kernel

private theorem slice_12 :
    FiniteBooleanRows.slice 806 32 (row 101 values) 12=true := by decide +kernel

private theorem slice_13 :
    FiniteBooleanRows.slice 806 32 (row 101 values) 13=true := by decide +kernel

private theorem slice_14 :
    FiniteBooleanRows.slice 806 32 (row 101 values) 14=true := by decide +kernel

private theorem slice_15 :
    FiniteBooleanRows.slice 806 32 (row 101 values) 15=true := by decide +kernel

private theorem slice_16 :
    FiniteBooleanRows.slice 806 32 (row 101 values) 16=true := by decide +kernel

private theorem slice_17 :
    FiniteBooleanRows.slice 806 32 (row 101 values) 17=true := by decide +kernel

private theorem slice_18 :
    FiniteBooleanRows.slice 806 32 (row 101 values) 18=true := by decide +kernel

private theorem slice_19 :
    FiniteBooleanRows.slice 806 32 (row 101 values) 19=true := by decide +kernel

private theorem slice_20 :
    FiniteBooleanRows.slice 806 32 (row 101 values) 20=true := by decide +kernel

private theorem slice_21 :
    FiniteBooleanRows.slice 806 32 (row 101 values) 21=true := by decide +kernel

private theorem slice_22 :
    FiniteBooleanRows.slice 806 32 (row 101 values) 22=true := by decide +kernel

private theorem slice_23 :
    FiniteBooleanRows.slice 806 32 (row 101 values) 23=true := by decide +kernel

private theorem slice_24 :
    FiniteBooleanRows.slice 806 32 (row 101 values) 24=true := by decide +kernel

private theorem slice_25 :
    FiniteBooleanRows.slice 806 32 (row 101 values) 25=true := by decide +kernel

private theorem rows : (List.range (order 101+1)).all (row 101 values)=true := by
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

theorem profile : Nonempty (Profile 101) :=
  profile_from_rows 101 values rows (by decide +kernel)

#print axioms profile

end Erdos556External.Even47ProfileData101
