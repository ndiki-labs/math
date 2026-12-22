module
import all Erdos556External.Even47ProfileWitness
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini. Private profile certificate for the half-length 95. -/
namespace Erdos556External.Even47ProfileData95

open Erdos556External.Even47Numerics
open Erdos556External.Even47ProfileWitness
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def values (s : Nat) : Nat :=
  if s<379 then
    if s<189 then
      if s<94 then
        if s<47 then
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
            if s<35 then
              if s<29 then
                if s<26 then
                  if s<24 then
                    253
                  else
                    276+24*(s-24)
                else
                  if s<27 then
                    325
                  else
                    351+27*(s-27)
              else
                if s<32 then
                  if s<30 then
                    406
                  else
                    435+30*(s-30)
                else
                  if s<33 then
                    496
                  else
                    528+33*(s-33)
            else
              if s<41 then
                if s<38 then
                  if s<36 then
                    595
                  else
                    630+36*(s-36)
                else
                  if s<39 then
                    703
                  else
                    741+39*(s-39)
              else
                if s<44 then
                  if s<42 then
                    820
                  else
                    861+42*(s-42)
                else
                  if s<45 then
                    946
                  else
                    990+45*(s-45)
        else
          if s<70 then
            if s<58 then
              if s<52 then
                if s<49 then
                  1081+47*(s-47)
                else
                  if s<50 then
                    1176
                  else
                    1225+50*(s-50)
              else
                if s<55 then
                  if s<53 then
                    1326
                  else
                    1378+53*(s-53)
                else
                  if s<56 then
                    1485
                  else
                    1540+56*(s-56)
            else
              if s<64 then
                if s<61 then
                  if s<59 then
                    1653
                  else
                    1711+59*(s-59)
                else
                  if s<62 then
                    1830
                  else
                    1891+62*(s-62)
              else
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
            if s<82 then
              if s<76 then
                if s<73 then
                  if s<71 then
                    2415
                  else
                    2485+71*(s-71)
                else
                  if s<74 then
                    2628
                  else
                    2701+74*(s-74)
              else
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
              if s<88 then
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
                if s<91 then
                  if s<89 then
                    3828
                  else
                    3916+89*(s-89)
                else
                  if s<92 then
                    4095
                  else
                    4186+92*(s-92)
      else
        if s<141 then
          if s<117 then
            if s<105 then
              if s<99 then
                if s<96 then
                  4371+94*(s-94)
                else
                  if s<97 then
                    4560
                  else
                    4656+97*(s-97)
              else
                if s<102 then
                  if s<100 then
                    4851
                  else
                    4950+100*(s-100)
                else
                  if s<103 then
                    5151
                  else
                    5253+103*(s-103)
            else
              if s<111 then
                if s<108 then
                  if s<106 then
                    5460
                  else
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
            if s<129 then
              if s<123 then
                if s<120 then
                  if s<118 then
                    6786
                  else
                    6903+118*(s-118)
                else
                  if s<121 then
                    7140
                  else
                    7260+121*(s-121)
              else
                if s<126 then
                  if s<124 then
                    7503
                  else
                    7626+124*(s-124)
                else
                  if s<127 then
                    7875
                  else
                    8001+127*(s-127)
            else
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
                  if s<139 then
                    9453
                  else
                    9591+139*(s-139)
        else
          if s<165 then
            if s<153 then
              if s<147 then
                if s<144 then
                  if s<142 then
                    9870
                  else
                    10011+142*(s-142)
                else
                  if s<145 then
                    10296
                  else
                    10440+145*(s-145)
              else
                if s<150 then
                  if s<148 then
                    10731
                  else
                    10878+148*(s-148)
                else
                  if s<151 then
                    11175
                  else
                    11325+151*(s-151)
            else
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
                  if s<163 then
                    13041
                  else
                    13203+163*(s-163)
          else
            if s<177 then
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
              if s<183 then
                if s<180 then
                  if s<178 then
                    15576
                  else
                    15753+178*(s-178)
                else
                  if s<181 then
                    16110
                  else
                    16290+181*(s-181)
              else
                if s<186 then
                  if s<184 then
                    16653
                  else
                    16836+184*(s-184)
                else
                  if s<187 then
                    17205
                  else
                    17391+187*(s-187)
    else
      if s<284 then
        if s<236 then
          if s<212 then
            if s<200 then
              if s<194 then
                if s<191 then
                  17766+1*(s-189)
                else
                  if s<192 then
                    17769
                  else
                    17772+4*(s-192)
              else
                if s<197 then
                  if s<195 then
                    17781
                  else
                    17787+7*(s-195)
                else
                  if s<198 then
                    17802
                  else
                    17811+10*(s-198)
            else
              if s<206 then
                if s<203 then
                  if s<201 then
                    17832
                  else
                    17844+13*(s-201)
                else
                  if s<204 then
                    17871
                  else
                    17886+16*(s-204)
              else
                if s<209 then
                  if s<207 then
                    17919
                  else
                    17937+19*(s-207)
                else
                  if s<210 then
                    17976
                  else
                    17997+22*(s-210)
          else
            if s<224 then
              if s<218 then
                if s<215 then
                  if s<213 then
                    18042
                  else
                    18066+25*(s-213)
                else
                  if s<216 then
                    18117
                  else
                    18144+28*(s-216)
              else
                if s<221 then
                  if s<219 then
                    18201
                  else
                    18231+31*(s-219)
                else
                  if s<222 then
                    18294
                  else
                    18327+34*(s-222)
            else
              if s<230 then
                if s<227 then
                  if s<225 then
                    18396
                  else
                    18432+37*(s-225)
                else
                  if s<228 then
                    18507
                  else
                    18546+40*(s-228)
              else
                if s<233 then
                  if s<231 then
                    18627
                  else
                    18669+43*(s-231)
                else
                  if s<234 then
                    18756
                  else
                    18801+46*(s-234)
        else
          if s<260 then
            if s<248 then
              if s<242 then
                if s<239 then
                  if s<237 then
                    18894
                  else
                    18942+49*(s-237)
                else
                  if s<240 then
                    19041
                  else
                    19092+52*(s-240)
              else
                if s<245 then
                  if s<243 then
                    19197
                  else
                    19251+55*(s-243)
                else
                  if s<246 then
                    19362
                  else
                    19419+58*(s-246)
            else
              if s<254 then
                if s<251 then
                  if s<249 then
                    19536
                  else
                    19596+61*(s-249)
                else
                  if s<252 then
                    19719
                  else
                    19782+64*(s-252)
              else
                if s<257 then
                  if s<255 then
                    19911
                  else
                    19977+67*(s-255)
                else
                  if s<258 then
                    20112
                  else
                    20181+70*(s-258)
          else
            if s<272 then
              if s<266 then
                if s<263 then
                  if s<261 then
                    20322
                  else
                    20394+73*(s-261)
                else
                  if s<264 then
                    20541
                  else
                    20616+76*(s-264)
              else
                if s<269 then
                  if s<267 then
                    20769
                  else
                    20847+79*(s-267)
                else
                  if s<270 then
                    21006
                  else
                    21087+82*(s-270)
            else
              if s<278 then
                if s<275 then
                  if s<273 then
                    21252
                  else
                    21336+85*(s-273)
                else
                  if s<276 then
                    21507
                  else
                    21594+88*(s-276)
              else
                if s<281 then
                  if s<279 then
                    21771
                  else
                    21861+91*(s-279)
                else
                  if s<282 then
                    22044
                  else
                    22137+94*(s-282)
      else
        if s<331 then
          if s<307 then
            if s<295 then
              if s<289 then
                if s<286 then
                  22326+96*(s-284)
                else
                  if s<287 then
                    22519
                  else
                    22617+99*(s-287)
              else
                if s<292 then
                  if s<290 then
                    22816
                  else
                    22917+102*(s-290)
                else
                  if s<293 then
                    23122
                  else
                    23226+105*(s-293)
            else
              if s<301 then
                if s<298 then
                  if s<296 then
                    23437
                  else
                    23544+108*(s-296)
                else
                  if s<299 then
                    23761
                  else
                    23871+111*(s-299)
              else
                if s<304 then
                  if s<302 then
                    24094
                  else
                    24207+114*(s-302)
                else
                  if s<305 then
                    24436
                  else
                    24552+117*(s-305)
          else
            if s<319 then
              if s<313 then
                if s<310 then
                  if s<308 then
                    24787
                  else
                    24906+120*(s-308)
                else
                  if s<311 then
                    25147
                  else
                    25269+123*(s-311)
              else
                if s<316 then
                  if s<314 then
                    25516
                  else
                    25641+126*(s-314)
                else
                  if s<317 then
                    25894
                  else
                    26022+129*(s-317)
            else
              if s<325 then
                if s<322 then
                  if s<320 then
                    26281
                  else
                    26412+132*(s-320)
                else
                  if s<323 then
                    26677
                  else
                    26811+135*(s-323)
              else
                if s<328 then
                  if s<326 then
                    27082
                  else
                    27219+138*(s-326)
                else
                  if s<329 then
                    27496
                  else
                    27636+141*(s-329)
        else
          if s<355 then
            if s<343 then
              if s<337 then
                if s<334 then
                  if s<332 then
                    27919
                  else
                    28062+144*(s-332)
                else
                  if s<335 then
                    28351
                  else
                    28497+147*(s-335)
              else
                if s<340 then
                  if s<338 then
                    28792
                  else
                    28941+150*(s-338)
                else
                  if s<341 then
                    29242
                  else
                    29394+153*(s-341)
            else
              if s<349 then
                if s<346 then
                  if s<344 then
                    29701
                  else
                    29856+156*(s-344)
                else
                  if s<347 then
                    30169
                  else
                    30327+159*(s-347)
              else
                if s<352 then
                  if s<350 then
                    30646
                  else
                    30807+162*(s-350)
                else
                  if s<353 then
                    31132
                  else
                    31296+165*(s-353)
          else
            if s<367 then
              if s<361 then
                if s<358 then
                  if s<356 then
                    31627
                  else
                    31794+168*(s-356)
                else
                  if s<359 then
                    32131
                  else
                    32301+171*(s-359)
              else
                if s<364 then
                  if s<362 then
                    32644
                  else
                    32817+174*(s-362)
                else
                  if s<365 then
                    33166
                  else
                    33342+177*(s-365)
            else
              if s<373 then
                if s<370 then
                  if s<368 then
                    33697
                  else
                    33876+180*(s-368)
                else
                  if s<371 then
                    34237
                  else
                    34419+183*(s-371)
              else
                if s<376 then
                  if s<374 then
                    34786
                  else
                    34971+186*(s-374)
                else
                  if s<377 then
                    35344
                  else
                    35532+189*(s-377)
  else
    if s<568 then
      if s<473 then
        if s<426 then
          if s<402 then
            if s<390 then
              if s<384 then
                if s<381 then
                  35883+100*(s-379)
                else
                  36084+101*(s-381)
              else
                if s<387 then
                  36387+102*(s-384)
                else
                  if s<388 then
                    36693
                  else
                    36795+103*(s-388)
            else
              if s<396 then
                if s<393 then
                  37001+103*(s-390)
                else
                  37311+104*(s-393)
              else
                if s<399 then
                  37623+105*(s-396)
                else
                  if s<400 then
                    37938
                  else
                    38043+106*(s-400)
          else
            if s<414 then
              if s<408 then
                if s<405 then
                  38255+106*(s-402)
                else
                  38574+107*(s-405)
              else
                if s<411 then
                  38895+108*(s-408)
                else
                  if s<412 then
                    39219
                  else
                    39327+109*(s-412)
            else
              if s<420 then
                if s<417 then
                  39545+109*(s-414)
                else
                  39873+110*(s-417)
              else
                if s<423 then
                  40203+111*(s-420)
                else
                  if s<424 then
                    40536
                  else
                    40647+112*(s-424)
        else
          if s<449 then
            if s<437 then
              if s<431 then
                if s<428 then
                  40871+112*(s-426)
                else
                  41095+113*(s-428)
              else
                if s<434 then
                  if s<432 then
                    41434
                  else
                    41547+114*(s-432)
                else
                  41775+114*(s-434)
            else
              if s<443 then
                if s<440 then
                  42118+115*(s-437)
                else
                  42463+116*(s-440)
              else
                if s<446 then
                  if s<444 then
                    42811
                  else
                    42927+117*(s-444)
                else
                  43161+117*(s-446)
          else
            if s<461 then
              if s<455 then
                if s<452 then
                  43513+118*(s-449)
                else
                  43867+119*(s-452)
              else
                if s<458 then
                  if s<456 then
                    44224
                  else
                    44343+120*(s-456)
                else
                  44583+120*(s-458)
            else
              if s<467 then
                if s<464 then
                  44944+121*(s-461)
                else
                  45307+122*(s-464)
              else
                if s<470 then
                  if s<468 then
                    45673
                  else
                    45795+123*(s-468)
                else
                  46041+123*(s-470)
      else
        if s<520 then
          if s<496 then
            if s<484 then
              if s<478 then
                if s<475 then
                  46411+124*(s-473)
                else
                  if s<476 then
                    46659
                  else
                    46783+125*(s-476)
              else
                if s<481 then
                  47033+125*(s-478)
                else
                  47409+126*(s-481)
            else
              if s<490 then
                if s<487 then
                  47787+127*(s-484)
                else
                  if s<488 then
                    48168
                  else
                    48295+128*(s-488)
              else
                if s<493 then
                  48551+128*(s-490)
                else
                  48936+129*(s-493)
          else
            if s<508 then
              if s<502 then
                if s<499 then
                  49323+130*(s-496)
                else
                  if s<500 then
                    49713
                  else
                    49843+131*(s-500)
              else
                if s<505 then
                  50105+131*(s-502)
                else
                  50499+132*(s-505)
            else
              if s<514 then
                if s<511 then
                  50895+133*(s-508)
                else
                  if s<512 then
                    51294
                  else
                    51427+134*(s-512)
              else
                if s<517 then
                  51695+134*(s-514)
                else
                  52098+135*(s-517)
        else
          if s<544 then
            if s<532 then
              if s<526 then
                if s<523 then
                  52503+136*(s-520)
                else
                  if s<524 then
                    52911
                  else
                    53047+137*(s-524)
              else
                if s<529 then
                  53321+137*(s-526)
                else
                  53733+138*(s-529)
            else
              if s<538 then
                if s<535 then
                  54147+139*(s-532)
                else
                  if s<536 then
                    54564
                  else
                    54703+140*(s-536)
              else
                if s<541 then
                  54983+140*(s-538)
                else
                  55404+141*(s-541)
          else
            if s<556 then
              if s<550 then
                if s<547 then
                  55827+142*(s-544)
                else
                  if s<548 then
                    56253
                  else
                    56395+143*(s-548)
              else
                if s<553 then
                  56681+143*(s-550)
                else
                  57111+144*(s-553)
            else
              if s<562 then
                if s<559 then
                  57543+145*(s-556)
                else
                  if s<560 then
                    57978
                  else
                    58123+146*(s-560)
              else
                if s<565 then
                  58415+146*(s-562)
                else
                  58854+147*(s-565)
    else
      if s<663 then
        if s<615 then
          if s<591 then
            if s<579 then
              if s<573 then
                59295+148*(s-568)
              else
                if s<576 then
                  60036+149*(s-573)
                else
                  60483+150*(s-576)
            else
              if s<585 then
                if s<582 then
                  if s<580 then
                    60933
                  else
                    61083+151*(s-580)
                else
                  61385+151*(s-582)
              else
                if s<588 then
                  61839+152*(s-585)
                else
                  62295+153*(s-588)
          else
            if s<603 then
              if s<597 then
                if s<594 then
                  if s<592 then
                    62754
                  else
                    62907+154*(s-592)
                else
                  63215+154*(s-594)
              else
                if s<600 then
                  63678+155*(s-597)
                else
                  64143+156*(s-600)
            else
              if s<609 then
                if s<606 then
                  if s<604 then
                    64611
                  else
                    64767+157*(s-604)
                else
                  65081+157*(s-606)
              else
                if s<612 then
                  65553+158*(s-609)
                else
                  66027+159*(s-612)
        else
          if s<639 then
            if s<627 then
              if s<621 then
                if s<618 then
                  if s<616 then
                    66504
                  else
                    66663+160*(s-616)
                else
                  66983+160*(s-618)
              else
                if s<624 then
                  67464+161*(s-621)
                else
                  67947+162*(s-624)
            else
              if s<633 then
                if s<630 then
                  if s<628 then
                    68433
                  else
                    68595+163*(s-628)
                else
                  68921+163*(s-630)
              else
                if s<636 then
                  69411+164*(s-633)
                else
                  69903+165*(s-636)
          else
            if s<651 then
              if s<645 then
                if s<642 then
                  if s<640 then
                    70398
                  else
                    70563+166*(s-640)
                else
                  70895+166*(s-642)
              else
                if s<648 then
                  71394+167*(s-645)
                else
                  71895+168*(s-648)
            else
              if s<657 then
                if s<654 then
                  if s<652 then
                    72399
                  else
                    72567+169*(s-652)
                else
                  72905+169*(s-654)
              else
                if s<660 then
                  73413+170*(s-657)
                else
                  73923+171*(s-660)
      else
        if s<710 then
          if s<686 then
            if s<674 then
              if s<668 then
                if s<665 then
                  74436+171*(s-663)
                else
                  74779+172*(s-665)
              else
                if s<671 then
                  if s<669 then
                    75295
                  else
                    75468+186*(s-669)
                else
                  if s<672 then
                    75843
                  else
                    76034+190*(s-672)
            else
              if s<680 then
                if s<677 then
                  76415+191*(s-674)
                else
                  if s<678 then
                    76988
                  else
                    77179+192*(s-678)
              else
                if s<683 then
                  if s<681 then
                    77563
                  else
                    77755+193*(s-681)
                else
                  78141+193*(s-683)
          else
            if s<698 then
              if s<692 then
                78720+194*(s-686)
              else
                if s<695 then
                  79885+195*(s-692)
                else
                  if s<696 then
                    80471
                  else
                    80667+195*(s-696)
            else
              if s<704 then
                if s<701 then
                  if s<699 then
                    81059
                  else
                    81255+197*(s-699)
                else
                  if s<702 then
                    81648
                  else
                    81845+198*(s-702)
              else
                if s<707 then
                  82240+198*(s-704)
                else
                  if s<708 then
                    82834
                  else
                    83033+198*(s-708)
        else
          if s<734 then
            if s<722 then
              if s<716 then
                if s<713 then
                  if s<711 then
                    83430
                  else
                    83629+200*(s-711)
                else
                  84028+200*(s-713)
              else
                if s<719 then
                  if s<717 then
                    84628
                  else
                    84829+200*(s-717)
                else
                  if s<720 then
                    85230
                  else
                    85432+201*(s-720)
            else
              if s<728 then
                if s<725 then
                  85835+202*(s-722)
                else
                  if s<726 then
                    86441
                  else
                    86644+202*(s-726)
              else
                if s<731 then
                  if s<729 then
                    87049
                  else
                    87253+203*(s-729)
                else
                  87660+204*(s-731)
          else
            if s<746 then
              if s<740 then
                if s<737 then
                  88272+205*(s-734)
                else
                  if s<738 then
                    88887
                  else
                    89092+206*(s-738)
              else
                if s<743 then
                  89504+206*(s-740)
                else
                  90122+207*(s-743)
            else
              if s<752 then
                if s<749 then
                  if s<747 then
                    90743
                  else
                    90950+208*(s-747)
                else
                  91366+208*(s-749)
              else
                if s<755 then
                  91991+209*(s-752)
                else
                  if s<756 then
                    92618
                  else
                    92827+210*(s-756)

private theorem slice_0 :
    FiniteBooleanRows.slice 758 32 (row 95 values) 0=true := by decide +kernel

private theorem slice_1 :
    FiniteBooleanRows.slice 758 32 (row 95 values) 1=true := by decide +kernel

private theorem slice_2 :
    FiniteBooleanRows.slice 758 32 (row 95 values) 2=true := by decide +kernel

private theorem slice_3 :
    FiniteBooleanRows.slice 758 32 (row 95 values) 3=true := by decide +kernel

private theorem slice_4 :
    FiniteBooleanRows.slice 758 32 (row 95 values) 4=true := by decide +kernel

private theorem slice_5 :
    FiniteBooleanRows.slice 758 32 (row 95 values) 5=true := by decide +kernel

private theorem slice_6 :
    FiniteBooleanRows.slice 758 32 (row 95 values) 6=true := by decide +kernel

private theorem slice_7 :
    FiniteBooleanRows.slice 758 32 (row 95 values) 7=true := by decide +kernel

private theorem slice_8 :
    FiniteBooleanRows.slice 758 32 (row 95 values) 8=true := by decide +kernel

private theorem slice_9 :
    FiniteBooleanRows.slice 758 32 (row 95 values) 9=true := by decide +kernel

private theorem slice_10 :
    FiniteBooleanRows.slice 758 32 (row 95 values) 10=true := by decide +kernel

private theorem slice_11 :
    FiniteBooleanRows.slice 758 32 (row 95 values) 11=true := by decide +kernel

private theorem slice_12 :
    FiniteBooleanRows.slice 758 32 (row 95 values) 12=true := by decide +kernel

private theorem slice_13 :
    FiniteBooleanRows.slice 758 32 (row 95 values) 13=true := by decide +kernel

private theorem slice_14 :
    FiniteBooleanRows.slice 758 32 (row 95 values) 14=true := by decide +kernel

private theorem slice_15 :
    FiniteBooleanRows.slice 758 32 (row 95 values) 15=true := by decide +kernel

private theorem slice_16 :
    FiniteBooleanRows.slice 758 32 (row 95 values) 16=true := by decide +kernel

private theorem slice_17 :
    FiniteBooleanRows.slice 758 32 (row 95 values) 17=true := by decide +kernel

private theorem slice_18 :
    FiniteBooleanRows.slice 758 32 (row 95 values) 18=true := by decide +kernel

private theorem slice_19 :
    FiniteBooleanRows.slice 758 32 (row 95 values) 19=true := by decide +kernel

private theorem slice_20 :
    FiniteBooleanRows.slice 758 32 (row 95 values) 20=true := by decide +kernel

private theorem slice_21 :
    FiniteBooleanRows.slice 758 32 (row 95 values) 21=true := by decide +kernel

private theorem slice_22 :
    FiniteBooleanRows.slice 758 32 (row 95 values) 22=true := by decide +kernel

private theorem slice_23 :
    FiniteBooleanRows.slice 758 32 (row 95 values) 23=true := by decide +kernel

private theorem rows : (List.range (order 95+1)).all (row 95 values)=true := by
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

theorem profile : Nonempty (Profile 95) :=
  profile_from_rows 95 values rows (by decide +kernel)

#print axioms profile

end Erdos556External.Even47ProfileData95
