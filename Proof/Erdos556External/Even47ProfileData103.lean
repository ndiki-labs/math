module
import all Erdos556External.Even47ProfileWitness
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini. Private profile certificate for the half-length 103. -/
namespace Erdos556External.Even47ProfileData103

open Erdos556External.Even47Numerics
open Erdos556External.Even47ProfileWitness
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def values (s : Nat) : Nat :=
  if s<411 then
    if s<205 then
      if s<102 then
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
          if s<76 then
            if s<63 then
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
                  if s<61 then
                    1770
                  else
                    1830+61*(s-61)
            else
              if s<69 then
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
                if s<72 then
                  if s<70 then
                    2346
                  else
                    2415+70*(s-70)
                else
                  if s<74 then
                    2556+72*(s-72)
                  else
                    2701+74*(s-74)
          else
            if s<89 then
              if s<82 then
                if s<79 then
                  if s<77 then
                    2850
                  else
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
                  if s<87 then
                    3570+85*(s-85)
                  else
                    3741+87*(s-87)
            else
              if s<95 then
                if s<92 then
                  if s<90 then
                    3916
                  else
                    4005+90*(s-90)
                else
                  if s<93 then
                    4186
                  else
                    4278+93*(s-93)
              else
                if s<98 then
                  if s<96 then
                    4465
                  else
                    4560+96*(s-96)
                else
                  if s<100 then
                    4753+98*(s-98)
                  else
                    4950+100*(s-100)
      else
        if s<153 then
          if s<127 then
            if s<114 then
              if s<108 then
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
              if s<120 then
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
                if s<123 then
                  if s<121 then
                    7140
                  else
                    7260+121*(s-121)
                else
                  if s<125 then
                    7503+123*(s-123)
                  else
                    7750+125*(s-125)
          else
            if s<140 then
              if s<133 then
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
                if s<136 then
                  if s<134 then
                    8778
                  else
                    8911+134*(s-134)
                else
                  if s<138 then
                    9180+136*(s-136)
                  else
                    9453+138*(s-138)
            else
              if s<146 then
                if s<143 then
                  if s<141 then
                    9730
                  else
                    9870+141*(s-141)
                else
                  if s<144 then
                    10153
                  else
                    10296+144*(s-144)
              else
                if s<149 then
                  if s<147 then
                    10585
                  else
                    10731+147*(s-147)
                else
                  if s<151 then
                    11026+149*(s-149)
                  else
                    11325+151*(s-151)
        else
          if s<179 then
            if s<166 then
              if s<159 then
                if s<156 then
                  if s<154 then
                    11628
                  else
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
                  if s<164 then
                    13041+162*(s-162)
                  else
                    13366+164*(s-164)
            else
              if s<172 then
                if s<169 then
                  if s<167 then
                    13695
                  else
                    13861+167*(s-167)
                else
                  if s<170 then
                    14196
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
            if s<192 then
              if s<185 then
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
                if s<188 then
                  if s<186 then
                    17020
                  else
                    17205+186*(s-186)
                else
                  if s<190 then
                    17578+188*(s-188)
                  else
                    17955+190*(s-190)
            else
              if s<198 then
                if s<195 then
                  if s<193 then
                    18336
                  else
                    18528+193*(s-193)
                else
                  if s<196 then
                    18915
                  else
                    19110+196*(s-196)
              else
                if s<201 then
                  if s<199 then
                    19503
                  else
                    19701+199*(s-199)
                else
                  if s<203 then
                    20100+201*(s-201)
                  else
                    20503+203*(s-203)
    else
      if s<308 then
        if s<256 then
          if s<230 then
            if s<217 then
              if s<211 then
                if s<208 then
                  if s<206 then
                    20910
                  else
                    20911+2*(s-206)
                else
                  if s<209 then
                    20916
                  else
                    20920+5*(s-209)
              else
                if s<214 then
                  if s<212 then
                    20931
                  else
                    20938+8*(s-212)
                else
                  if s<215 then
                    20955
                  else
                    20965+11*(s-215)
            else
              if s<223 then
                if s<220 then
                  if s<218 then
                    20988
                  else
                    21001+14*(s-218)
                else
                  if s<221 then
                    21030
                  else
                    21046+17*(s-221)
              else
                if s<226 then
                  if s<224 then
                    21081
                  else
                    21100+20*(s-224)
                else
                  if s<228 then
                    21141+22*(s-226)
                  else
                    21186+24*(s-228)
          else
            if s<243 then
              if s<236 then
                if s<233 then
                  if s<231 then
                    21235
                  else
                    21261+27*(s-231)
                else
                  if s<234 then
                    21316
                  else
                    21345+30*(s-234)
              else
                if s<239 then
                  if s<237 then
                    21406
                  else
                    21438+33*(s-237)
                else
                  if s<241 then
                    21505+35*(s-239)
                  else
                    21576+37*(s-241)
            else
              if s<249 then
                if s<246 then
                  if s<244 then
                    21651
                  else
                    21690+40*(s-244)
                else
                  if s<247 then
                    21771
                  else
                    21813+43*(s-247)
              else
                if s<252 then
                  if s<250 then
                    21900
                  else
                    21945+46*(s-250)
                else
                  if s<254 then
                    22038+48*(s-252)
                  else
                    22135+50*(s-254)
        else
          if s<282 then
            if s<269 then
              if s<262 then
                if s<259 then
                  if s<257 then
                    22236
                  else
                    22288+53*(s-257)
                else
                  if s<260 then
                    22395
                  else
                    22450+56*(s-260)
              else
                if s<265 then
                  if s<263 then
                    22563
                  else
                    22621+59*(s-263)
                else
                  if s<267 then
                    22740+61*(s-265)
                  else
                    22863+63*(s-267)
            else
              if s<275 then
                if s<272 then
                  if s<270 then
                    22990
                  else
                    23055+66*(s-270)
                else
                  if s<273 then
                    23188
                  else
                    23256+69*(s-273)
              else
                if s<278 then
                  if s<276 then
                    23395
                  else
                    23466+72*(s-276)
                else
                  if s<280 then
                    23611+74*(s-278)
                  else
                    23760+76*(s-280)
          else
            if s<295 then
              if s<288 then
                if s<285 then
                  if s<283 then
                    23913
                  else
                    23991+79*(s-283)
                else
                  if s<286 then
                    24150
                  else
                    24231+82*(s-286)
              else
                if s<291 then
                  if s<289 then
                    24396
                  else
                    24480+85*(s-289)
                else
                  if s<293 then
                    24651+87*(s-291)
                  else
                    24826+89*(s-293)
            else
              if s<301 then
                if s<298 then
                  if s<296 then
                    25005
                  else
                    25096+92*(s-296)
                else
                  if s<299 then
                    25281
                  else
                    25375+95*(s-299)
              else
                if s<304 then
                  if s<302 then
                    25566
                  else
                    25663+98*(s-302)
                else
                  if s<306 then
                    25860+100*(s-304)
                  else
                    26061+102*(s-306)
      else
        if s<359 then
          if s<333 then
            if s<320 then
              if s<314 then
                if s<311 then
                  if s<309 then
                    26266
                  else
                    26370+105*(s-309)
                else
                  if s<312 then
                    26581
                  else
                    26688+108*(s-312)
              else
                if s<317 then
                  if s<315 then
                    26905
                  else
                    27015+111*(s-315)
                else
                  if s<318 then
                    27238
                  else
                    27351+114*(s-318)
            else
              if s<326 then
                if s<323 then
                  if s<321 then
                    27580
                  else
                    27696+117*(s-321)
                else
                  if s<324 then
                    27931
                  else
                    28050+120*(s-324)
              else
                if s<329 then
                  if s<327 then
                    28291
                  else
                    28413+123*(s-327)
                else
                  if s<331 then
                    28660+125*(s-329)
                  else
                    28911+127*(s-331)
          else
            if s<346 then
              if s<339 then
                if s<336 then
                  if s<334 then
                    29166
                  else
                    29295+130*(s-334)
                else
                  if s<337 then
                    29556
                  else
                    29688+133*(s-337)
              else
                if s<342 then
                  if s<340 then
                    29955
                  else
                    30090+136*(s-340)
                else
                  if s<344 then
                    30363+138*(s-342)
                  else
                    30640+140*(s-344)
            else
              if s<352 then
                if s<349 then
                  if s<347 then
                    30921
                  else
                    31063+143*(s-347)
                else
                  if s<350 then
                    31350
                  else
                    31495+146*(s-350)
              else
                if s<355 then
                  if s<353 then
                    31788
                  else
                    31936+149*(s-353)
                else
                  if s<357 then
                    32235+151*(s-355)
                  else
                    32538+153*(s-357)
        else
          if s<385 then
            if s<372 then
              if s<365 then
                if s<362 then
                  if s<360 then
                    32845
                  else
                    33000+156*(s-360)
                else
                  if s<363 then
                    33313
                  else
                    33471+159*(s-363)
              else
                if s<368 then
                  if s<366 then
                    33790
                  else
                    33951+162*(s-366)
                else
                  if s<370 then
                    34276+164*(s-368)
                  else
                    34605+166*(s-370)
            else
              if s<378 then
                if s<375 then
                  if s<373 then
                    34938
                  else
                    35106+169*(s-373)
                else
                  if s<376 then
                    35445
                  else
                    35616+172*(s-376)
              else
                if s<381 then
                  if s<379 then
                    35961
                  else
                    36135+175*(s-379)
                else
                  if s<383 then
                    36486+177*(s-381)
                  else
                    36841+179*(s-383)
          else
            if s<398 then
              if s<391 then
                if s<388 then
                  if s<386 then
                    37200
                  else
                    37381+182*(s-386)
                else
                  if s<389 then
                    37746
                  else
                    37930+185*(s-389)
              else
                if s<394 then
                  if s<392 then
                    38301
                  else
                    38488+188*(s-392)
                else
                  if s<396 then
                    38865+190*(s-394)
                  else
                    39246+192*(s-396)
            else
              if s<404 then
                if s<401 then
                  if s<399 then
                    39631
                  else
                    39825+195*(s-399)
                else
                  if s<402 then
                    40216
                  else
                    40413+198*(s-402)
              else
                if s<407 then
                  if s<405 then
                    40810
                  else
                    41010+201*(s-405)
                else
                  if s<409 then
                    41413+203*(s-407)
                  else
                    41820+205*(s-409)
  else
    if s<616 then
      if s<513 then
        if s<462 then
          if s<436 then
            if s<423 then
              if s<417 then
                if s<414 then
                  if s<412 then
                    42171
                  else
                    42279+109*(s-412)
                else
                  42497+109*(s-414)
              else
                if s<420 then
                  42825+110*(s-417)
                else
                  43155+111*(s-420)
            else
              if s<429 then
                if s<426 then
                  if s<424 then
                    43488
                  else
                    43599+112*(s-424)
                else
                  43823+112*(s-426)
              else
                if s<432 then
                  44160+113*(s-429)
                else
                  44499+114*(s-432)
          else
            if s<449 then
              if s<442 then
                if s<439 then
                  44955+115*(s-436)
                else
                  if s<440 then
                    45300
                  else
                    45415+116*(s-440)
              else
                if s<445 then
                  45647+116*(s-442)
                else
                  45996+117*(s-445)
            else
              if s<455 then
                if s<452 then
                  46465+118*(s-449)
                else
                  46819+119*(s-452)
              else
                if s<458 then
                  if s<456 then
                    47176
                  else
                    47295+120*(s-456)
                else
                  if s<460 then
                    47535+120*(s-458)
                  else
                    47775+121*(s-460)
        else
          if s<487 then
            if s<474 then
              if s<468 then
                if s<465 then
                  48017+121*(s-462)
                else
                  48381+122*(s-465)
              else
                if s<471 then
                  48747+123*(s-468)
                else
                  if s<472 then
                    49116
                  else
                    49239+124*(s-472)
            else
              if s<480 then
                if s<477 then
                  49487+124*(s-474)
                else
                  49860+125*(s-477)
              else
                if s<483 then
                  50235+126*(s-480)
                else
                  if s<485 then
                    50613+126*(s-483)
                  else
                    50866+127*(s-485)
          else
            if s<500 then
              if s<493 then
                if s<490 then
                  if s<488 then
                    51120
                  else
                    51247+128*(s-488)
                else
                  51503+128*(s-490)
              else
                if s<496 then
                  51888+129*(s-493)
                else
                  52275+130*(s-496)
            else
              if s<506 then
                if s<503 then
                  52795+131*(s-500)
                else
                  if s<504 then
                    53188
                  else
                    53319+132*(s-504)
              else
                if s<509 then
                  53583+132*(s-506)
                else
                  53980+133*(s-509)
      else
        if s<564 then
          if s<538 then
            if s<525 then
              if s<519 then
                if s<516 then
                  54513+134*(s-513)
                else
                  54915+135*(s-516)
              else
                if s<522 then
                  if s<520 then
                    55320
                  else
                    55455+136*(s-520)
                else
                  55727+136*(s-522)
            else
              if s<531 then
                if s<528 then
                  56136+137*(s-525)
                else
                  56547+138*(s-528)
              else
                if s<534 then
                  if s<532 then
                    56961
                  else
                    57099+139*(s-532)
                else
                  if s<536 then
                    57377+139*(s-534)
                  else
                    57655+140*(s-536)
          else
            if s<551 then
              if s<544 then
                if s<541 then
                  57935+140*(s-538)
                else
                  58356+141*(s-541)
              else
                if s<547 then
                  58779+142*(s-544)
                else
                  if s<549 then
                    59205+142*(s-547)
                  else
                    59490+143*(s-549)
            else
              if s<557 then
                if s<554 then
                  if s<552 then
                    59776
                  else
                    59919+144*(s-552)
                else
                  60207+144*(s-554)
              else
                if s<560 then
                  60640+145*(s-557)
                else
                  61075+146*(s-560)
        else
          if s<590 then
            if s<577 then
              if s<570 then
                if s<567 then
                  61659+147*(s-564)
                else
                  if s<568 then
                    62100
                  else
                    62247+148*(s-568)
              else
                if s<573 then
                  62543+148*(s-570)
                else
                  62988+149*(s-573)
            else
              if s<583 then
                if s<580 then
                  63585+150*(s-577)
                else
                  64035+151*(s-580)
              else
                if s<586 then
                  if s<584 then
                    64488
                  else
                    64639+152*(s-584)
                else
                  if s<588 then
                    64943+152*(s-586)
                  else
                    65247+153*(s-588)
          else
            if s<603 then
              if s<596 then
                if s<593 then
                  65553+153*(s-590)
                else
                  66013+154*(s-593)
              else
                if s<599 then
                  66475+155*(s-596)
                else
                  if s<601 then
                    66940+155*(s-599)
                  else
                    67251+156*(s-601)
            else
              if s<609 then
                if s<606 then
                  if s<604 then
                    67563
                  else
                    67719+157*(s-604)
                else
                  68033+157*(s-606)
              else
                if s<612 then
                  68505+158*(s-609)
                else
                  68979+159*(s-612)
    else
      if s<719 then
        if s<667 then
          if s<641 then
            if s<628 then
              if s<622 then
                if s<619 then
                  69615+160*(s-616)
                else
                  if s<620 then
                    70095
                  else
                    70255+161*(s-620)
              else
                if s<625 then
                  70577+161*(s-622)
                else
                  71061+162*(s-625)
            else
              if s<634 then
                if s<631 then
                  71547+163*(s-628)
                else
                  if s<632 then
                    72036
                  else
                    72199+164*(s-632)
              else
                if s<637 then
                  72527+164*(s-634)
                else
                  73020+165*(s-637)
          else
            if s<654 then
              if s<647 then
                if s<644 then
                  73681+166*(s-641)
                else
                  74179+167*(s-644)
              else
                if s<650 then
                  if s<648 then
                    74680
                  else
                    74847+168*(s-648)
                else
                  if s<652 then
                    75183+168*(s-650)
                  else
                    75519+169*(s-652)
            else
              if s<660 then
                if s<657 then
                  75857+169*(s-654)
                else
                  76365+170*(s-657)
              else
                if s<663 then
                  76875+171*(s-660)
                else
                  if s<665 then
                    77388+171*(s-663)
                  else
                    77731+172*(s-665)
        else
          if s<693 then
            if s<680 then
              if s<673 then
                if s<670 then
                  if s<668 then
                    78075
                  else
                    78247+173*(s-668)
                else
                  78593+173*(s-670)
              else
                if s<676 then
                  79113+174*(s-673)
                else
                  79635+175*(s-676)
            else
              if s<686 then
                if s<683 then
                  80335+176*(s-680)
                else
                  if s<684 then
                    80863
                  else
                    81039+177*(s-684)
              else
                if s<689 then
                  81393+177*(s-686)
                else
                  81925+178*(s-689)
          else
            if s<706 then
              if s<699 then
                if s<696 then
                  82638+179*(s-693)
                else
                  83175+180*(s-696)
              else
                if s<702 then
                  if s<700 then
                    83715
                  else
                    83895+181*(s-700)
                else
                  if s<704 then
                    84257+181*(s-702)
                  else
                    84619+182*(s-704)
            else
              if s<712 then
                if s<709 then
                  84983+182*(s-706)
                else
                  85530+183*(s-709)
              else
                if s<715 then
                  86079+184*(s-712)
                else
                  if s<717 then
                    86631+186*(s-715)
                  else
                    87021+204*(s-717)
      else
        if s<770 then
          if s<744 then
            if s<731 then
              if s<725 then
                if s<722 then
                  87429+204*(s-719)
                else
                  88042+205*(s-722)
              else
                if s<728 then
                  88657+206*(s-725)
                else
                  if s<729 then
                    89275
                  else
                    89481+207*(s-729)
            else
              if s<737 then
                if s<734 then
                  if s<732 then
                    89894
                  else
                    90101+208*(s-732)
                else
                  90516+208*(s-734)
              else
                if s<740 then
                  if s<738 then
                    91140
                  else
                    91348+209*(s-738)
                else
                  if s<742 then
                    91765+209*(s-740)
                  else
                    92184+209*(s-742)
          else
            if s<757 then
              if s<750 then
                if s<747 then
                  92603+210*(s-744)
                else
                  93233+211*(s-747)
              else
                if s<753 then
                  if s<751 then
                    93866
                  else
                    94077+212*(s-751)
                else
                  94501+212*(s-753)
            else
              if s<763 then
                if s<760 then
                  95350+213*(s-757)
                else
                  if s<761 then
                    95990
                  else
                    96203+214*(s-761)
              else
                if s<766 then
                  if s<764 then
                    96631
                  else
                    96846+214*(s-764)
                else
                  if s<768 then
                    97275+215*(s-766)
                  else
                    97705+216*(s-768)
        else
          if s<796 then
            if s<783 then
              if s<776 then
                if s<773 then
                  98136+216*(s-770)
                else
                  if s<774 then
                    98785
                  else
                    99001+217*(s-774)
              else
                if s<779 then
                  if s<777 then
                    99435
                  else
                    99652+218*(s-777)
                else
                  100088+218*(s-779)
            else
              if s<789 then
                if s<786 then
                  100961+219*(s-783)
                else
                  101618+220*(s-786)
              else
                if s<792 then
                  if s<790 then
                    102278
                  else
                    102498+221*(s-790)
                else
                  if s<794 then
                    102939+221*(s-792)
                  else
                    103382+221*(s-794)
          else
            if s<809 then
              if s<802 then
                if s<799 then
                  103825+222*(s-796)
                else
                  if s<800 then
                    104491
                  else
                    104714+222*(s-800)
              else
                if s<805 then
                  if s<803 then
                    105159
                  else
                    105383+223*(s-803)
                else
                  if s<807 then
                    105830+224*(s-805)
                  else
                    106278+225*(s-807)
            else
              if s<815 then
                if s<812 then
                  106727+225*(s-809)
                else
                  107402+226*(s-812)
              else
                if s<818 then
                  if s<816 then
                    108080
                  else
                    108306+227*(s-816)
                else
                  if s<820 then
                    108759+227*(s-818)
                  else
                    109213+228*(s-820)

private theorem slice_0 :
    FiniteBooleanRows.slice 822 32 (row 103 values) 0=true := by decide +kernel

private theorem slice_1 :
    FiniteBooleanRows.slice 822 32 (row 103 values) 1=true := by decide +kernel

private theorem slice_2 :
    FiniteBooleanRows.slice 822 32 (row 103 values) 2=true := by decide +kernel

private theorem slice_3 :
    FiniteBooleanRows.slice 822 32 (row 103 values) 3=true := by decide +kernel

private theorem slice_4 :
    FiniteBooleanRows.slice 822 32 (row 103 values) 4=true := by decide +kernel

private theorem slice_5 :
    FiniteBooleanRows.slice 822 32 (row 103 values) 5=true := by decide +kernel

private theorem slice_6 :
    FiniteBooleanRows.slice 822 32 (row 103 values) 6=true := by decide +kernel

private theorem slice_7 :
    FiniteBooleanRows.slice 822 32 (row 103 values) 7=true := by decide +kernel

private theorem slice_8 :
    FiniteBooleanRows.slice 822 32 (row 103 values) 8=true := by decide +kernel

private theorem slice_9 :
    FiniteBooleanRows.slice 822 32 (row 103 values) 9=true := by decide +kernel

private theorem slice_10 :
    FiniteBooleanRows.slice 822 32 (row 103 values) 10=true := by decide +kernel

private theorem slice_11 :
    FiniteBooleanRows.slice 822 32 (row 103 values) 11=true := by decide +kernel

private theorem slice_12 :
    FiniteBooleanRows.slice 822 32 (row 103 values) 12=true := by decide +kernel

private theorem slice_13 :
    FiniteBooleanRows.slice 822 32 (row 103 values) 13=true := by decide +kernel

private theorem slice_14 :
    FiniteBooleanRows.slice 822 32 (row 103 values) 14=true := by decide +kernel

private theorem slice_15 :
    FiniteBooleanRows.slice 822 32 (row 103 values) 15=true := by decide +kernel

private theorem slice_16 :
    FiniteBooleanRows.slice 822 32 (row 103 values) 16=true := by decide +kernel

private theorem slice_17 :
    FiniteBooleanRows.slice 822 32 (row 103 values) 17=true := by decide +kernel

private theorem slice_18 :
    FiniteBooleanRows.slice 822 32 (row 103 values) 18=true := by decide +kernel

private theorem slice_19 :
    FiniteBooleanRows.slice 822 32 (row 103 values) 19=true := by decide +kernel

private theorem slice_20 :
    FiniteBooleanRows.slice 822 32 (row 103 values) 20=true := by decide +kernel

private theorem slice_21 :
    FiniteBooleanRows.slice 822 32 (row 103 values) 21=true := by decide +kernel

private theorem slice_22 :
    FiniteBooleanRows.slice 822 32 (row 103 values) 22=true := by decide +kernel

private theorem slice_23 :
    FiniteBooleanRows.slice 822 32 (row 103 values) 23=true := by decide +kernel

private theorem slice_24 :
    FiniteBooleanRows.slice 822 32 (row 103 values) 24=true := by decide +kernel

private theorem slice_25 :
    FiniteBooleanRows.slice 822 32 (row 103 values) 25=true := by decide +kernel

private theorem rows : (List.range (order 103+1)).all (row 103 values)=true := by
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

theorem profile : Nonempty (Profile 103) :=
  profile_from_rows 103 values rows (by decide +kernel)

#print axioms profile

end Erdos556External.Even47ProfileData103
