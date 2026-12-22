module
import all Erdos556External.Even47ProfileWitness
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini. Private profile certificate for the half-length 86. -/
namespace Erdos556External.Even47ProfileData86

open Erdos556External.Even47Numerics
open Erdos556External.Even47ProfileWitness
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def values (s : Nat) : Nat :=
  if s<343 then
    if s<171 then
      if s<85 then
        if s<42 then
          if s<21 then
            if s<10 then
              if s<5 then
                if s<2 then
                  0+0*(s-0)
                else
                  if s<3 then
                    1
                  else
                    3+3*(s-3)
              else
                if s<7 then
                  10+5*(s-5)
                else
                  if s<8 then
                    21
                  else
                    28+8*(s-8)
            else
              if s<15 then
                if s<12 then
                  45+10*(s-10)
                else
                  if s<13 then
                    66
                  else
                    78+13*(s-13)
              else
                if s<18 then
                  if s<16 then
                    105
                  else
                    120+16*(s-16)
                else
                  if s<19 then
                    153
                  else
                    171+19*(s-19)
          else
            if s<31 then
              if s<26 then
                if s<23 then
                  210+21*(s-21)
                else
                  if s<24 then
                    253
                  else
                    276+24*(s-24)
              else
                if s<28 then
                  325+26*(s-26)
                else
                  if s<29 then
                    378
                  else
                    406+29*(s-29)
            else
              if s<36 then
                if s<33 then
                  465+31*(s-31)
                else
                  if s<34 then
                    528
                  else
                    561+34*(s-34)
              else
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
          if s<63 then
            if s<52 then
              if s<47 then
                if s<44 then
                  861+42*(s-42)
                else
                  if s<45 then
                    946
                  else
                    990+45*(s-45)
              else
                if s<49 then
                  1081+47*(s-47)
                else
                  if s<50 then
                    1176
                  else
                    1225+50*(s-50)
            else
              if s<57 then
                if s<54 then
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
            if s<74 then
              if s<68 then
                if s<65 then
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
                  if s<72 then
                    2485
                  else
                    2556+72*(s-72)
            else
              if s<79 then
                if s<76 then
                  2701+74*(s-74)
                else
                  if s<77 then
                    2850
                  else
                    2926+77*(s-77)
              else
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
        if s<128 then
          if s<106 then
            if s<95 then
              if s<90 then
                if s<87 then
                  3570+85*(s-85)
                else
                  if s<88 then
                    3741
                  else
                    3828+88*(s-88)
              else
                if s<92 then
                  4005+90*(s-90)
                else
                  if s<93 then
                    4186
                  else
                    4278+93*(s-93)
            else
              if s<100 then
                if s<97 then
                  4465+95*(s-95)
                else
                  if s<98 then
                    4656
                  else
                    4753+98*(s-98)
              else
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
            if s<117 then
              if s<111 then
                if s<108 then
                  5565+106*(s-106)
                else
                  if s<109 then
                    5778
                  else
                    5886+109*(s-109)
              else
                if s<114 then
                  if s<112 then
                    6105
                  else
                    6216+112*(s-112)
                else
                  if s<115 then
                    6441
                  else
                    6555+115*(s-115)
            else
              if s<122 then
                if s<119 then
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
                  if s<126 then
                    7750
                  else
                    7875+126*(s-126)
        else
          if s<149 then
            if s<138 then
              if s<133 then
                if s<130 then
                  8128+128*(s-128)
                else
                  if s<131 then
                    8385
                  else
                    8515+131*(s-131)
              else
                if s<135 then
                  8778+133*(s-133)
                else
                  if s<136 then
                    9045
                  else
                    9180+136*(s-136)
            else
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
            if s<160 then
              if s<154 then
                if s<151 then
                  11026+149*(s-149)
                else
                  if s<152 then
                    11325
                  else
                    11476+152*(s-152)
              else
                if s<157 then
                  if s<155 then
                    11781
                  else
                    11935+155*(s-155)
                else
                  if s<158 then
                    12246
                  else
                    12403+158*(s-158)
            else
              if s<165 then
                if s<162 then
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
                  if s<169 then
                    14028
                  else
                    14196+169*(s-169)
    else
      if s<257 then
        if s<214 then
          if s<192 then
            if s<181 then
              if s<176 then
                if s<173 then
                  14535+1*(s-171)
                else
                  if s<174 then
                    14538
                  else
                    14541+4*(s-174)
              else
                if s<178 then
                  14550+6*(s-176)
                else
                  if s<179 then
                    14563
                  else
                    14571+9*(s-179)
            else
              if s<186 then
                if s<183 then
                  14590+11*(s-181)
                else
                  if s<184 then
                    14613
                  else
                    14626+14*(s-184)
              else
                if s<189 then
                  if s<187 then
                    14655
                  else
                    14671+17*(s-187)
                else
                  if s<190 then
                    14706
                  else
                    14725+20*(s-190)
          else
            if s<203 then
              if s<197 then
                if s<194 then
                  14766+22*(s-192)
                else
                  if s<195 then
                    14811
                  else
                    14835+25*(s-195)
              else
                if s<200 then
                  if s<198 then
                    14886
                  else
                    14913+28*(s-198)
                else
                  if s<201 then
                    14970
                  else
                    15000+31*(s-201)
            else
              if s<208 then
                if s<205 then
                  15063+33*(s-203)
                else
                  if s<206 then
                    15130
                  else
                    15165+36*(s-206)
              else
                if s<211 then
                  if s<209 then
                    15238
                  else
                    15276+39*(s-209)
                else
                  if s<212 then
                    15355
                  else
                    15396+42*(s-212)
        else
          if s<235 then
            if s<224 then
              if s<219 then
                if s<216 then
                  15481+44*(s-214)
                else
                  if s<217 then
                    15570
                  else
                    15616+47*(s-217)
              else
                if s<221 then
                  15711+49*(s-219)
                else
                  if s<222 then
                    15810
                  else
                    15861+52*(s-222)
            else
              if s<229 then
                if s<226 then
                  15966+54*(s-224)
                else
                  if s<227 then
                    16075
                  else
                    16131+57*(s-227)
              else
                if s<232 then
                  if s<230 then
                    16246
                  else
                    16305+60*(s-230)
                else
                  if s<233 then
                    16426
                  else
                    16488+63*(s-233)
          else
            if s<246 then
              if s<240 then
                if s<237 then
                  16615+65*(s-235)
                else
                  if s<238 then
                    16746
                  else
                    16813+68*(s-238)
              else
                if s<243 then
                  if s<241 then
                    16950
                  else
                    17020+71*(s-241)
                else
                  if s<244 then
                    17163
                  else
                    17236+74*(s-244)
            else
              if s<251 then
                if s<248 then
                  17385+76*(s-246)
                else
                  if s<249 then
                    17538
                  else
                    17616+79*(s-249)
              else
                if s<254 then
                  if s<252 then
                    17775
                  else
                    17856+82*(s-252)
                else
                  if s<255 then
                    18021
                  else
                    18105+85*(s-255)
      else
        if s<300 then
          if s<278 then
            if s<267 then
              if s<262 then
                if s<259 then
                  18276+87*(s-257)
                else
                  if s<260 then
                    18451
                  else
                    18540+90*(s-260)
              else
                if s<264 then
                  18721+92*(s-262)
                else
                  if s<265 then
                    18906
                  else
                    19000+95*(s-265)
            else
              if s<272 then
                if s<269 then
                  19191+97*(s-267)
                else
                  if s<270 then
                    19386
                  else
                    19485+100*(s-270)
              else
                if s<275 then
                  if s<273 then
                    19686
                  else
                    19788+103*(s-273)
                else
                  if s<276 then
                    19995
                  else
                    20100+106*(s-276)
          else
            if s<289 then
              if s<283 then
                if s<280 then
                  20313+108*(s-278)
                else
                  if s<281 then
                    20530
                  else
                    20640+111*(s-281)
              else
                if s<286 then
                  if s<284 then
                    20863
                  else
                    20976+114*(s-284)
                else
                  if s<287 then
                    21205
                  else
                    21321+117*(s-287)
            else
              if s<294 then
                if s<291 then
                  21556+119*(s-289)
                else
                  if s<292 then
                    21795
                  else
                    21916+122*(s-292)
              else
                if s<297 then
                  if s<295 then
                    22161
                  else
                    22285+125*(s-295)
                else
                  if s<298 then
                    22536
                  else
                    22663+128*(s-298)
        else
          if s<321 then
            if s<310 then
              if s<305 then
                if s<302 then
                  22920+130*(s-300)
                else
                  if s<303 then
                    23181
                  else
                    23313+133*(s-303)
              else
                if s<307 then
                  23580+135*(s-305)
                else
                  if s<308 then
                    23851
                  else
                    23988+138*(s-308)
            else
              if s<315 then
                if s<312 then
                  24265+140*(s-310)
                else
                  if s<313 then
                    24546
                  else
                    24688+143*(s-313)
              else
                if s<318 then
                  if s<316 then
                    24975
                  else
                    25120+146*(s-316)
                else
                  if s<319 then
                    25413
                  else
                    25561+149*(s-319)
          else
            if s<332 then
              if s<326 then
                if s<323 then
                  25860+151*(s-321)
                else
                  if s<324 then
                    26163
                  else
                    26316+154*(s-324)
              else
                if s<329 then
                  if s<327 then
                    26625
                  else
                    26781+157*(s-327)
                else
                  if s<330 then
                    27096
                  else
                    27255+160*(s-330)
            else
              if s<337 then
                if s<334 then
                  27576+162*(s-332)
                else
                  if s<335 then
                    27901
                  else
                    28065+165*(s-335)
              else
                if s<340 then
                  if s<338 then
                    28396
                  else
                    28563+168*(s-338)
                else
                  if s<341 then
                    28900
                  else
                    29070+171*(s-341)
  else
    if s<514 then
      if s<428 then
        if s<385 then
          if s<364 then
            if s<353 then
              if s<348 then
                if s<345 then
                  29421+91*(s-343)
                else
                  29604+92*(s-345)
              else
                29880+93*(s-348)
            else
              if s<358 then
                if s<355 then
                  30346+94*(s-353)
                else
                  if s<356 then
                    30534
                  else
                    30628+95*(s-356)
              else
                if s<361 then
                  30818+95*(s-358)
                else
                  31104+96*(s-361)
          else
            if s<374 then
              if s<369 then
                31392+97*(s-364)
              else
                if s<371 then
                  31878+98*(s-369)
                else
                  if s<372 then
                    32074
                  else
                    32172+99*(s-372)
            else
              if s<379 then
                if s<376 then
                  32370+99*(s-374)
                else
                  32568+100*(s-376)
              else
                if s<382 then
                  if s<380 then
                    32868
                  else
                    32968+101*(s-380)
                else
                  33170+101*(s-382)
        else
          if s<406 then
            if s<395 then
              if s<390 then
                if s<387 then
                  33474+102*(s-385)
                else
                  if s<388 then
                    33678
                  else
                    33780+103*(s-388)
              else
                if s<392 then
                  33986+103*(s-390)
                else
                  34192+104*(s-392)
            else
              if s<400 then
                if s<397 then
                  34504+104*(s-395)
                else
                  34713+105*(s-397)
              else
                if s<403 then
                  35028+106*(s-400)
                else
                  if s<404 then
                    35346
                  else
                    35452+107*(s-404)
          else
            if s<417 then
              if s<411 then
                if s<408 then
                  35666+107*(s-406)
                else
                  35880+108*(s-408)
              else
                if s<414 then
                  if s<412 then
                    36204
                  else
                    36312+109*(s-412)
                else
                  36530+109*(s-414)
            else
              if s<422 then
                if s<419 then
                  36858+110*(s-417)
                else
                  if s<420 then
                    37078
                  else
                    37188+111*(s-420)
              else
                if s<425 then
                  37410+111*(s-422)
                else
                  37744+112*(s-425)
      else
        if s<471 then
          if s<449 then
            if s<438 then
              if s<433 then
                38080+113*(s-428)
              else
                if s<435 then
                  38646+114*(s-433)
                else
                  if s<436 then
                    38874
                  else
                    38988+115*(s-436)
            else
              if s<443 then
                if s<440 then
                  39218+115*(s-438)
                else
                  39448+116*(s-440)
              else
                if s<446 then
                  if s<444 then
                    39796
                  else
                    39912+117*(s-444)
                else
                  40146+117*(s-446)
          else
            if s<460 then
              if s<454 then
                if s<451 then
                  40498+118*(s-449)
                else
                  if s<452 then
                    40734
                  else
                    40852+119*(s-452)
              else
                if s<457 then
                  41090+119*(s-454)
                else
                  41448+120*(s-457)
            else
              if s<465 then
                41808+121*(s-460)
              else
                if s<468 then
                  42414+122*(s-465)
                else
                  42780+123*(s-468)
        else
          if s<492 then
            if s<481 then
              if s<476 then
                if s<473 then
                  43149+123*(s-471)
                else
                  43396+124*(s-473)
              else
                43768+125*(s-476)
            else
              if s<486 then
                if s<483 then
                  44394+126*(s-481)
                else
                  if s<484 then
                    44646
                  else
                    44772+127*(s-484)
              else
                if s<489 then
                  45026+127*(s-486)
                else
                  45408+128*(s-489)
          else
            if s<503 then
              if s<497 then
                45792+129*(s-492)
              else
                if s<500 then
                  46438+130*(s-497)
                else
                  46828+131*(s-500)
            else
              if s<508 then
                if s<505 then
                  47221+131*(s-503)
                else
                  47484+132*(s-505)
              else
                if s<511 then
                  47880+133*(s-508)
                else
                  if s<512 then
                    48279
                  else
                    48412+134*(s-512)
    else
      if s<600 then
        if s<557 then
          if s<535 then
            if s<524 then
              if s<519 then
                if s<516 then
                  48680+134*(s-514)
                else
                  48948+135*(s-516)
              else
                if s<521 then
                  49353+135*(s-519)
                else
                  49624+136*(s-521)
            else
              if s<529 then
                50032+137*(s-524)
              else
                if s<532 then
                  50718+138*(s-529)
                else
                  51132+139*(s-532)
          else
            if s<546 then
              if s<540 then
                if s<537 then
                  51549+139*(s-535)
                else
                  51828+140*(s-537)
              else
                if s<543 then
                  52248+141*(s-540)
                else
                  if s<544 then
                    52671
                  else
                    52812+142*(s-544)
            else
              if s<551 then
                if s<548 then
                  53096+142*(s-546)
                else
                  53380+143*(s-548)
              else
                if s<554 then
                  if s<552 then
                    53809
                  else
                    53952+144*(s-552)
                else
                  54240+144*(s-554)
        else
          if s<578 then
            if s<567 then
              if s<562 then
                if s<559 then
                  54673+145*(s-557)
                else
                  if s<560 then
                    54963
                  else
                    55108+146*(s-560)
              else
                if s<564 then
                  55400+146*(s-562)
                else
                  55692+147*(s-564)
            else
              if s<572 then
                if s<569 then
                  56133+147*(s-567)
                else
                  56428+148*(s-569)
              else
                if s<575 then
                  56872+149*(s-572)
                else
                  if s<576 then
                    57319
                  else
                    57468+150*(s-576)
          else
            if s<589 then
              if s<583 then
                if s<580 then
                  57768+150*(s-578)
                else
                  58068+151*(s-580)
              else
                if s<586 then
                  if s<584 then
                    58521
                  else
                    58672+152*(s-584)
                else
                  58976+152*(s-586)
            else
              if s<594 then
                if s<591 then
                  59433+153*(s-589)
                else
                  if s<592 then
                    59739
                  else
                    59892+154*(s-592)
              else
                if s<597 then
                  60200+154*(s-594)
                else
                  60663+155*(s-597)
      else
        if s<643 then
          if s<621 then
            if s<610 then
              if s<605 then
                61128+156*(s-600)
              else
                if s<607 then
                  61909+157*(s-605)
                else
                  if s<608 then
                    62223
                  else
                    62380+158*(s-608)
            else
              if s<615 then
                if s<612 then
                  62696+158*(s-610)
                else
                  63012+159*(s-612)
              else
                if s<618 then
                  if s<616 then
                    63489
                  else
                    63648+160*(s-616)
                else
                  63968+175*(s-618)
          else
            if s<632 then
              if s<626 then
                if s<623 then
                  64493+175*(s-621)
                else
                  64843+176*(s-623)
              else
                if s<629 then
                  if s<627 then
                    65371
                  else
                    65548+176*(s-627)
                else
                  if s<630 then
                    65901
                  else
                    66078+178*(s-630)
            else
              if s<637 then
                if s<634 then
                  66433+178*(s-632)
                else
                  if s<635 then
                    66789
                  else
                    66968+178*(s-635)
              else
                if s<640 then
                  67325+179*(s-637)
                else
                  67862+180*(s-640)
        else
          if s<664 then
            if s<653 then
              if s<648 then
                if s<645 then
                  68402+180*(s-643)
                else
                  68763+181*(s-645)
              else
                if s<650 then
                  69306+181*(s-648)
                else
                  69669+182*(s-650)
            else
              if s<658 then
                if s<655 then
                  70216+182*(s-653)
                else
                  if s<656 then
                    70581
                  else
                    70764+184*(s-656)
              else
                if s<661 then
                  71131+184*(s-658)
                else
                  if s<662 then
                    71683
                  else
                    71868+184*(s-662)
          else
            if s<675 then
              if s<669 then
                if s<666 then
                  72237+185*(s-664)
                else
                  if s<667 then
                    72608
                  else
                    72793+186*(s-667)
              else
                if s<672 then
                  if s<670 then
                    73165
                  else
                    73352+186*(s-670)
                else
                  73725+187*(s-672)
            else
              if s<680 then
                if s<677 then
                  74287+187*(s-675)
                else
                  if s<678 then
                    74662
                  else
                    74850+189*(s-678)
              else
                if s<683 then
                  75227+189*(s-680)
                else
                  if s<684 then
                    75795
                  else
                    75984+190*(s-684)

private theorem slice_0 :
    FiniteBooleanRows.slice 686 32 (row 86 values) 0=true := by decide +kernel

private theorem slice_1 :
    FiniteBooleanRows.slice 686 32 (row 86 values) 1=true := by decide +kernel

private theorem slice_2 :
    FiniteBooleanRows.slice 686 32 (row 86 values) 2=true := by decide +kernel

private theorem slice_3 :
    FiniteBooleanRows.slice 686 32 (row 86 values) 3=true := by decide +kernel

private theorem slice_4 :
    FiniteBooleanRows.slice 686 32 (row 86 values) 4=true := by decide +kernel

private theorem slice_5 :
    FiniteBooleanRows.slice 686 32 (row 86 values) 5=true := by decide +kernel

private theorem slice_6 :
    FiniteBooleanRows.slice 686 32 (row 86 values) 6=true := by decide +kernel

private theorem slice_7 :
    FiniteBooleanRows.slice 686 32 (row 86 values) 7=true := by decide +kernel

private theorem slice_8 :
    FiniteBooleanRows.slice 686 32 (row 86 values) 8=true := by decide +kernel

private theorem slice_9 :
    FiniteBooleanRows.slice 686 32 (row 86 values) 9=true := by decide +kernel

private theorem slice_10 :
    FiniteBooleanRows.slice 686 32 (row 86 values) 10=true := by decide +kernel

private theorem slice_11 :
    FiniteBooleanRows.slice 686 32 (row 86 values) 11=true := by decide +kernel

private theorem slice_12 :
    FiniteBooleanRows.slice 686 32 (row 86 values) 12=true := by decide +kernel

private theorem slice_13 :
    FiniteBooleanRows.slice 686 32 (row 86 values) 13=true := by decide +kernel

private theorem slice_14 :
    FiniteBooleanRows.slice 686 32 (row 86 values) 14=true := by decide +kernel

private theorem slice_15 :
    FiniteBooleanRows.slice 686 32 (row 86 values) 15=true := by decide +kernel

private theorem slice_16 :
    FiniteBooleanRows.slice 686 32 (row 86 values) 16=true := by decide +kernel

private theorem slice_17 :
    FiniteBooleanRows.slice 686 32 (row 86 values) 17=true := by decide +kernel

private theorem slice_18 :
    FiniteBooleanRows.slice 686 32 (row 86 values) 18=true := by decide +kernel

private theorem slice_19 :
    FiniteBooleanRows.slice 686 32 (row 86 values) 19=true := by decide +kernel

private theorem slice_20 :
    FiniteBooleanRows.slice 686 32 (row 86 values) 20=true := by decide +kernel

private theorem slice_21 :
    FiniteBooleanRows.slice 686 32 (row 86 values) 21=true := by decide +kernel

private theorem rows : (List.range (order 86+1)).all (row 86 values)=true := by
  apply FiniteBooleanRows.of_slices (width := 32) (by decide)
  intro i within
  change i<22 at within
  have possible : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14
    ∨ i=15 ∨ i=16 ∨ i=17 ∨ i=18 ∨ i=19 ∨ i=20 ∨ i=21 := by omega
  rcases possible with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

theorem profile : Nonempty (Profile 86) :=
  profile_from_rows 86 values rows (by decide +kernel)

#print axioms profile

end Erdos556External.Even47ProfileData86
