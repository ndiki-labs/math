module
import all Erdos556External.Even47ProfileWitness
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini. Private profile certificate for the half-length 80. -/
namespace Erdos556External.Even47ProfileData80

open Erdos556External.Even47Numerics
open Erdos556External.Even47ProfileWitness
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def values (s : Nat) : Nat :=
  if s<319 then
    if s<159 then
      if s<79 then
        if s<39 then
          if s<19 then
            if s<9 then
              if s<4 then
                if s<2 then
                  0+0*(s-0)
                else
                  1+2*(s-2)
              else
                if s<6 then
                  6+4*(s-4)
                else
                  if s<7 then
                    15
                  else
                    21+7*(s-7)
            else
              if s<14 then
                if s<11 then
                  36+9*(s-9)
                else
                  if s<12 then
                    55
                  else
                    66+12*(s-12)
              else
                if s<16 then
                  91+14*(s-14)
                else
                  if s<17 then
                    120
                  else
                    136+17*(s-17)
          else
            if s<29 then
              if s<24 then
                if s<21 then
                  171+19*(s-19)
                else
                  if s<22 then
                    210
                  else
                    231+22*(s-22)
              else
                if s<26 then
                  276+24*(s-24)
                else
                  if s<27 then
                    325
                  else
                    351+27*(s-27)
            else
              if s<34 then
                if s<31 then
                  406+29*(s-29)
                else
                  if s<32 then
                    465
                  else
                    496+32*(s-32)
              else
                if s<36 then
                  561+34*(s-34)
                else
                  if s<37 then
                    630
                  else
                    666+37*(s-37)
        else
          if s<59 then
            if s<49 then
              if s<44 then
                if s<41 then
                  741+39*(s-39)
                else
                  if s<42 then
                    820
                  else
                    861+42*(s-42)
              else
                if s<46 then
                  946+44*(s-44)
                else
                  if s<47 then
                    1035
                  else
                    1081+47*(s-47)
            else
              if s<54 then
                if s<51 then
                  1176+49*(s-49)
                else
                  if s<52 then
                    1275
                  else
                    1326+52*(s-52)
              else
                if s<56 then
                  1431+54*(s-54)
                else
                  if s<57 then
                    1540
                  else
                    1596+57*(s-57)
          else
            if s<69 then
              if s<64 then
                if s<61 then
                  1711+59*(s-59)
                else
                  if s<62 then
                    1830
                  else
                    1891+62*(s-62)
              else
                if s<66 then
                  2016+64*(s-64)
                else
                  if s<67 then
                    2145
                  else
                    2211+67*(s-67)
            else
              if s<74 then
                if s<71 then
                  2346+69*(s-69)
                else
                  if s<72 then
                    2485
                  else
                    2556+72*(s-72)
              else
                if s<76 then
                  2701+74*(s-74)
                else
                  if s<77 then
                    2850
                  else
                    2926+77*(s-77)
      else
        if s<119 then
          if s<99 then
            if s<89 then
              if s<84 then
                if s<81 then
                  3081+79*(s-79)
                else
                  if s<82 then
                    3240
                  else
                    3321+82*(s-82)
              else
                if s<86 then
                  3486+84*(s-84)
                else
                  if s<87 then
                    3655
                  else
                    3741+87*(s-87)
            else
              if s<94 then
                if s<91 then
                  3916+89*(s-89)
                else
                  if s<92 then
                    4095
                  else
                    4186+92*(s-92)
              else
                if s<96 then
                  4371+94*(s-94)
                else
                  if s<97 then
                    4560
                  else
                    4656+97*(s-97)
          else
            if s<109 then
              if s<104 then
                if s<101 then
                  4851+99*(s-99)
                else
                  if s<102 then
                    5050
                  else
                    5151+102*(s-102)
              else
                if s<106 then
                  5356+104*(s-104)
                else
                  if s<107 then
                    5565
                  else
                    5671+107*(s-107)
            else
              if s<114 then
                if s<111 then
                  5886+109*(s-109)
                else
                  if s<112 then
                    6105
                  else
                    6216+112*(s-112)
              else
                if s<116 then
                  6441+114*(s-114)
                else
                  if s<117 then
                    6670
                  else
                    6786+117*(s-117)
        else
          if s<139 then
            if s<129 then
              if s<124 then
                if s<121 then
                  7021+119*(s-119)
                else
                  if s<122 then
                    7260
                  else
                    7381+122*(s-122)
              else
                if s<126 then
                  7626+124*(s-124)
                else
                  if s<127 then
                    7875
                  else
                    8001+127*(s-127)
            else
              if s<134 then
                if s<131 then
                  8256+129*(s-129)
                else
                  if s<132 then
                    8515
                  else
                    8646+132*(s-132)
              else
                if s<136 then
                  8911+134*(s-134)
                else
                  if s<137 then
                    9180
                  else
                    9316+137*(s-137)
          else
            if s<149 then
              if s<144 then
                if s<141 then
                  9591+139*(s-139)
                else
                  if s<142 then
                    9870
                  else
                    10011+142*(s-142)
              else
                if s<146 then
                  10296+144*(s-144)
                else
                  if s<147 then
                    10585
                  else
                    10731+147*(s-147)
            else
              if s<154 then
                if s<151 then
                  11026+149*(s-149)
                else
                  if s<152 then
                    11325
                  else
                    11476+152*(s-152)
              else
                if s<156 then
                  11781+154*(s-154)
                else
                  if s<157 then
                    12090
                  else
                    12246+157*(s-157)
    else
      if s<239 then
        if s<199 then
          if s<179 then
            if s<169 then
              if s<164 then
                if s<161 then
                  12561+1*(s-159)
                else
                  if s<162 then
                    12564
                  else
                    12567+4*(s-162)
              else
                if s<166 then
                  12576+6*(s-164)
                else
                  if s<167 then
                    12589
                  else
                    12597+9*(s-167)
            else
              if s<174 then
                if s<171 then
                  12616+11*(s-169)
                else
                  if s<172 then
                    12639
                  else
                    12652+14*(s-172)
              else
                if s<176 then
                  12681+16*(s-174)
                else
                  if s<177 then
                    12714
                  else
                    12732+19*(s-177)
          else
            if s<189 then
              if s<184 then
                if s<181 then
                  12771+21*(s-179)
                else
                  if s<182 then
                    12814
                  else
                    12837+24*(s-182)
              else
                if s<186 then
                  12886+26*(s-184)
                else
                  if s<187 then
                    12939
                  else
                    12967+29*(s-187)
            else
              if s<194 then
                if s<191 then
                  13026+31*(s-189)
                else
                  if s<192 then
                    13089
                  else
                    13122+34*(s-192)
              else
                if s<196 then
                  13191+36*(s-194)
                else
                  if s<197 then
                    13264
                  else
                    13302+39*(s-197)
        else
          if s<219 then
            if s<209 then
              if s<204 then
                if s<201 then
                  13381+41*(s-199)
                else
                  if s<202 then
                    13464
                  else
                    13507+44*(s-202)
              else
                if s<206 then
                  13596+46*(s-204)
                else
                  if s<207 then
                    13689
                  else
                    13737+49*(s-207)
            else
              if s<214 then
                if s<211 then
                  13836+51*(s-209)
                else
                  if s<212 then
                    13939
                  else
                    13992+54*(s-212)
              else
                if s<216 then
                  14101+56*(s-214)
                else
                  if s<217 then
                    14214
                  else
                    14272+59*(s-217)
          else
            if s<229 then
              if s<224 then
                if s<221 then
                  14391+61*(s-219)
                else
                  if s<222 then
                    14514
                  else
                    14577+64*(s-222)
              else
                if s<226 then
                  14706+66*(s-224)
                else
                  if s<227 then
                    14839
                  else
                    14907+69*(s-227)
            else
              if s<234 then
                if s<231 then
                  15046+71*(s-229)
                else
                  if s<232 then
                    15189
                  else
                    15262+74*(s-232)
              else
                if s<236 then
                  15411+76*(s-234)
                else
                  if s<237 then
                    15564
                  else
                    15642+79*(s-237)
      else
        if s<279 then
          if s<259 then
            if s<249 then
              if s<244 then
                if s<241 then
                  15801+81*(s-239)
                else
                  if s<242 then
                    15964
                  else
                    16047+84*(s-242)
              else
                if s<246 then
                  16216+86*(s-244)
                else
                  if s<247 then
                    16389
                  else
                    16477+89*(s-247)
            else
              if s<254 then
                if s<251 then
                  16656+91*(s-249)
                else
                  if s<252 then
                    16839
                  else
                    16932+94*(s-252)
              else
                if s<256 then
                  17121+96*(s-254)
                else
                  if s<257 then
                    17314
                  else
                    17412+99*(s-257)
          else
            if s<269 then
              if s<264 then
                if s<261 then
                  17611+101*(s-259)
                else
                  if s<262 then
                    17814
                  else
                    17917+104*(s-262)
              else
                if s<266 then
                  18126+106*(s-264)
                else
                  if s<267 then
                    18339
                  else
                    18447+109*(s-267)
            else
              if s<274 then
                if s<271 then
                  18666+111*(s-269)
                else
                  if s<272 then
                    18889
                  else
                    19002+114*(s-272)
              else
                if s<276 then
                  19231+116*(s-274)
                else
                  if s<277 then
                    19464
                  else
                    19582+119*(s-277)
        else
          if s<299 then
            if s<289 then
              if s<284 then
                if s<281 then
                  19821+121*(s-279)
                else
                  if s<282 then
                    20064
                  else
                    20187+124*(s-282)
              else
                if s<286 then
                  20436+126*(s-284)
                else
                  if s<287 then
                    20689
                  else
                    20817+129*(s-287)
            else
              if s<294 then
                if s<291 then
                  21076+131*(s-289)
                else
                  if s<292 then
                    21339
                  else
                    21472+134*(s-292)
              else
                if s<296 then
                  21741+136*(s-294)
                else
                  if s<297 then
                    22014
                  else
                    22152+139*(s-297)
          else
            if s<309 then
              if s<304 then
                if s<301 then
                  22431+141*(s-299)
                else
                  if s<302 then
                    22714
                  else
                    22857+144*(s-302)
              else
                if s<306 then
                  23146+146*(s-304)
                else
                  if s<307 then
                    23439
                  else
                    23587+149*(s-307)
            else
              if s<314 then
                if s<311 then
                  23886+151*(s-309)
                else
                  if s<312 then
                    24189
                  else
                    24342+154*(s-312)
              else
                if s<316 then
                  24651+156*(s-314)
                else
                  if s<317 then
                    24964
                  else
                    25122+159*(s-317)
  else
    if s<478 then
      if s<398 then
        if s<358 then
          if s<338 then
            if s<328 then
              if s<323 then
                if s<321 then
                  25473+85*(s-319)
                else
                  25644+86*(s-321)
              else
                if s<325 then
                  25816+86*(s-323)
                else
                  25989+87*(s-325)
            else
              if s<333 then
                26250+88*(s-328)
              else
                if s<335 then
                  26691+89*(s-333)
                else
                  if s<336 then
                    26869
                  else
                    26958+90*(s-336)
          else
            if s<348 then
              if s<343 then
                if s<340 then
                  27138+90*(s-338)
                else
                  27318+91*(s-340)
              else
                if s<345 then
                  27591+91*(s-343)
                else
                  27774+92*(s-345)
            else
              if s<353 then
                28050+93*(s-348)
              else
                if s<355 then
                  28516+94*(s-353)
                else
                  if s<356 then
                    28704
                  else
                    28798+95*(s-356)
        else
          if s<378 then
            if s<368 then
              if s<363 then
                if s<360 then
                  28988+95*(s-358)
                else
                  29178+96*(s-360)
              else
                if s<365 then
                  29466+96*(s-363)
                else
                  29659+97*(s-365)
            else
              if s<373 then
                29950+98*(s-368)
              else
                if s<375 then
                  30441+99*(s-373)
                else
                  if s<376 then
                    30639
                  else
                    30738+100*(s-376)
          else
            if s<388 then
              if s<383 then
                if s<380 then
                  30938+100*(s-378)
                else
                  31138+101*(s-380)
              else
                if s<385 then
                  31441+101*(s-383)
                else
                  31644+102*(s-385)
            else
              if s<393 then
                31950+103*(s-388)
              else
                if s<395 then
                  32466+104*(s-393)
                else
                  if s<396 then
                    32674
                  else
                    32778+105*(s-396)
      else
        if s<438 then
          if s<418 then
            if s<408 then
              if s<403 then
                if s<400 then
                  32988+105*(s-398)
                else
                  33198+106*(s-400)
              else
                if s<405 then
                  33516+106*(s-403)
                else
                  33729+107*(s-405)
            else
              if s<413 then
                34050+108*(s-408)
              else
                if s<415 then
                  34591+109*(s-413)
                else
                  if s<416 then
                    34809
                  else
                    34918+110*(s-416)
          else
            if s<428 then
              if s<423 then
                if s<420 then
                  35138+110*(s-418)
                else
                  35358+111*(s-420)
              else
                if s<425 then
                  35691+111*(s-423)
                else
                  35914+112*(s-425)
            else
              if s<433 then
                36250+113*(s-428)
              else
                if s<435 then
                  36816+114*(s-433)
                else
                  if s<436 then
                    37044
                  else
                    37158+115*(s-436)
        else
          if s<458 then
            if s<448 then
              if s<443 then
                if s<440 then
                  37388+115*(s-438)
                else
                  37618+116*(s-440)
              else
                if s<445 then
                  37966+116*(s-443)
                else
                  38199+117*(s-445)
            else
              if s<453 then
                38550+118*(s-448)
              else
                if s<455 then
                  39141+119*(s-453)
                else
                  if s<456 then
                    39379
                  else
                    39498+120*(s-456)
          else
            if s<468 then
              if s<463 then
                if s<460 then
                  39738+120*(s-458)
                else
                  39978+121*(s-460)
              else
                if s<465 then
                  40341+121*(s-463)
                else
                  40584+122*(s-465)
            else
              if s<473 then
                40950+123*(s-468)
              else
                if s<475 then
                  41566+124*(s-473)
                else
                  if s<476 then
                    41814
                  else
                    41938+125*(s-476)
    else
      if s<558 then
        if s<518 then
          if s<498 then
            if s<488 then
              if s<483 then
                if s<480 then
                  42188+125*(s-478)
                else
                  42438+126*(s-480)
              else
                if s<485 then
                  42816+126*(s-483)
                else
                  43069+127*(s-485)
            else
              if s<493 then
                43450+128*(s-488)
              else
                if s<495 then
                  44091+129*(s-493)
                else
                  if s<496 then
                    44349
                  else
                    44478+130*(s-496)
          else
            if s<508 then
              if s<503 then
                if s<500 then
                  44738+130*(s-498)
                else
                  44998+131*(s-500)
              else
                if s<505 then
                  45391+131*(s-503)
                else
                  45654+132*(s-505)
            else
              if s<513 then
                46050+133*(s-508)
              else
                if s<515 then
                  46716+134*(s-513)
                else
                  if s<516 then
                    46984
                  else
                    47118+135*(s-516)
        else
          if s<538 then
            if s<528 then
              if s<523 then
                if s<520 then
                  47388+135*(s-518)
                else
                  47658+136*(s-520)
              else
                if s<525 then
                  48066+136*(s-523)
                else
                  48339+137*(s-525)
            else
              if s<533 then
                48750+138*(s-528)
              else
                if s<535 then
                  49441+139*(s-533)
                else
                  if s<536 then
                    49719
                  else
                    49858+140*(s-536)
          else
            if s<548 then
              if s<543 then
                if s<540 then
                  50138+140*(s-538)
                else
                  50418+141*(s-540)
              else
                if s<545 then
                  50841+141*(s-543)
                else
                  51124+142*(s-545)
            else
              if s<553 then
                51550+143*(s-548)
              else
                if s<555 then
                  52266+144*(s-553)
                else
                  if s<556 then
                    52554
                  else
                    52698+145*(s-556)
      else
        if s<598 then
          if s<578 then
            if s<568 then
              if s<563 then
                if s<560 then
                  52988+145*(s-558)
                else
                  53278+146*(s-560)
              else
                if s<565 then
                  53716+146*(s-563)
                else
                  54009+147*(s-565)
            else
              if s<573 then
                54450+148*(s-568)
              else
                if s<575 then
                  55191+149*(s-573)
                else
                  if s<576 then
                    55489
                  else
                    55638+150*(s-576)
          else
            if s<588 then
              if s<583 then
                if s<580 then
                  55938+150*(s-578)
                else
                  56238+151*(s-580)
              else
                if s<585 then
                  56691+151*(s-583)
                else
                  56996+165*(s-585)
            else
              if s<593 then
                if s<590 then
                  57491+165*(s-588)
                else
                  57822+166*(s-590)
              else
                if s<595 then
                  58321+166*(s-593)
                else
                  58654+167*(s-595)
        else
          if s<618 then
            if s<608 then
              if s<603 then
                if s<600 then
                  59156+167*(s-598)
                else
                  if s<601 then
                    59491
                  else
                    59660+168*(s-601)
              else
                if s<605 then
                  59997+169*(s-603)
                else
                  if s<606 then
                    60335
                  else
                    60504+170*(s-606)
            else
              if s<613 then
                if s<610 then
                  60843+171*(s-608)
                else
                  if s<611 then
                    61184
                  else
                    61354+171*(s-611)
              else
                if s<615 then
                  61696+171*(s-613)
                else
                  if s<616 then
                    62039
                  else
                    62210+172*(s-616)
          else
            if s<628 then
              if s<623 then
                if s<620 then
                  62554+172*(s-618)
                else
                  62899+173*(s-620)
              else
                if s<625 then
                  63418+174*(s-623)
                else
                  63765+174*(s-625)
            else
              if s<633 then
                if s<630 then
                  64288+174*(s-628)
                else
                  if s<631 then
                    64637
                  else
                    64812+176*(s-631)
              else
                if s<635 then
                  65163+176*(s-633)
                else
                  if s<636 then
                    65515
                  else
                    65691+177*(s-636)

private theorem slice_0 :
    FiniteBooleanRows.slice 638 32 (row 80 values) 0=true := by decide +kernel

private theorem slice_1 :
    FiniteBooleanRows.slice 638 32 (row 80 values) 1=true := by decide +kernel

private theorem slice_2 :
    FiniteBooleanRows.slice 638 32 (row 80 values) 2=true := by decide +kernel

private theorem slice_3 :
    FiniteBooleanRows.slice 638 32 (row 80 values) 3=true := by decide +kernel

private theorem slice_4 :
    FiniteBooleanRows.slice 638 32 (row 80 values) 4=true := by decide +kernel

private theorem slice_5 :
    FiniteBooleanRows.slice 638 32 (row 80 values) 5=true := by decide +kernel

private theorem slice_6 :
    FiniteBooleanRows.slice 638 32 (row 80 values) 6=true := by decide +kernel

private theorem slice_7 :
    FiniteBooleanRows.slice 638 32 (row 80 values) 7=true := by decide +kernel

private theorem slice_8 :
    FiniteBooleanRows.slice 638 32 (row 80 values) 8=true := by decide +kernel

private theorem slice_9 :
    FiniteBooleanRows.slice 638 32 (row 80 values) 9=true := by decide +kernel

private theorem slice_10 :
    FiniteBooleanRows.slice 638 32 (row 80 values) 10=true := by decide +kernel

private theorem slice_11 :
    FiniteBooleanRows.slice 638 32 (row 80 values) 11=true := by decide +kernel

private theorem slice_12 :
    FiniteBooleanRows.slice 638 32 (row 80 values) 12=true := by decide +kernel

private theorem slice_13 :
    FiniteBooleanRows.slice 638 32 (row 80 values) 13=true := by decide +kernel

private theorem slice_14 :
    FiniteBooleanRows.slice 638 32 (row 80 values) 14=true := by decide +kernel

private theorem slice_15 :
    FiniteBooleanRows.slice 638 32 (row 80 values) 15=true := by decide +kernel

private theorem slice_16 :
    FiniteBooleanRows.slice 638 32 (row 80 values) 16=true := by decide +kernel

private theorem slice_17 :
    FiniteBooleanRows.slice 638 32 (row 80 values) 17=true := by decide +kernel

private theorem slice_18 :
    FiniteBooleanRows.slice 638 32 (row 80 values) 18=true := by decide +kernel

private theorem slice_19 :
    FiniteBooleanRows.slice 638 32 (row 80 values) 19=true := by decide +kernel

private theorem rows : (List.range (order 80+1)).all (row 80 values)=true := by
  apply FiniteBooleanRows.of_slices (width := 32) (by decide)
  intro i within
  change i<20 at within
  have possible : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14
    ∨ i=15 ∨ i=16 ∨ i=17 ∨ i=18 ∨ i=19 := by omega
  rcases possible with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl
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

theorem profile : Nonempty (Profile 80) :=
  profile_from_rows 80 values rows (by decide +kernel)

#print axioms profile

end Erdos556External.Even47ProfileData80
