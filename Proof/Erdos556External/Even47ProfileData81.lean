module
import all Erdos556External.Even47ProfileWitness
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini. Private profile certificate for the half-length 81. -/
namespace Erdos556External.Even47ProfileData81

open Erdos556External.Even47Numerics
open Erdos556External.Even47ProfileWitness
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def values (s : Nat) : Nat :=
  if s<323 then
    if s<161 then
      if s<80 then
        if s<40 then
          if s<20 then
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
                if s<17 then
                  105+15*(s-15)
                else
                  if s<18 then
                    136
                  else
                    153+18*(s-18)
          else
            if s<30 then
              if s<25 then
                if s<22 then
                  190+20*(s-20)
                else
                  if s<23 then
                    231
                  else
                    253+23*(s-23)
              else
                if s<27 then
                  300+25*(s-25)
                else
                  if s<28 then
                    351
                  else
                    378+28*(s-28)
            else
              if s<35 then
                if s<32 then
                  435+30*(s-30)
                else
                  if s<33 then
                    496
                  else
                    528+33*(s-33)
              else
                if s<37 then
                  595+35*(s-35)
                else
                  if s<38 then
                    666
                  else
                    703+38*(s-38)
        else
          if s<60 then
            if s<50 then
              if s<45 then
                if s<42 then
                  780+40*(s-40)
                else
                  if s<43 then
                    861
                  else
                    903+43*(s-43)
              else
                if s<47 then
                  990+45*(s-45)
                else
                  if s<48 then
                    1081
                  else
                    1128+48*(s-48)
            else
              if s<55 then
                if s<52 then
                  1225+50*(s-50)
                else
                  if s<53 then
                    1326
                  else
                    1378+53*(s-53)
              else
                if s<57 then
                  1485+55*(s-55)
                else
                  if s<58 then
                    1596
                  else
                    1653+58*(s-58)
          else
            if s<70 then
              if s<65 then
                if s<62 then
                  1770+60*(s-60)
                else
                  if s<63 then
                    1891
                  else
                    1953+63*(s-63)
              else
                if s<67 then
                  2080+65*(s-65)
                else
                  if s<68 then
                    2211
                  else
                    2278+68*(s-68)
            else
              if s<75 then
                if s<72 then
                  2415+70*(s-70)
                else
                  if s<73 then
                    2556
                  else
                    2628+73*(s-73)
              else
                if s<77 then
                  2775+75*(s-75)
                else
                  if s<78 then
                    2926
                  else
                    3003+78*(s-78)
      else
        if s<120 then
          if s<100 then
            if s<90 then
              if s<85 then
                if s<82 then
                  3160+80*(s-80)
                else
                  if s<83 then
                    3321
                  else
                    3403+83*(s-83)
              else
                if s<87 then
                  3570+85*(s-85)
                else
                  if s<88 then
                    3741
                  else
                    3828+88*(s-88)
            else
              if s<95 then
                if s<92 then
                  4005+90*(s-90)
                else
                  if s<93 then
                    4186
                  else
                    4278+93*(s-93)
              else
                if s<97 then
                  4465+95*(s-95)
                else
                  if s<98 then
                    4656
                  else
                    4753+98*(s-98)
          else
            if s<110 then
              if s<105 then
                if s<102 then
                  4950+100*(s-100)
                else
                  if s<103 then
                    5151
                  else
                    5253+103*(s-103)
              else
                if s<107 then
                  5460+105*(s-105)
                else
                  if s<108 then
                    5671
                  else
                    5778+108*(s-108)
            else
              if s<115 then
                if s<112 then
                  5995+110*(s-110)
                else
                  if s<113 then
                    6216
                  else
                    6328+113*(s-113)
              else
                if s<117 then
                  6555+115*(s-115)
                else
                  if s<118 then
                    6786
                  else
                    6903+118*(s-118)
        else
          if s<140 then
            if s<130 then
              if s<125 then
                if s<122 then
                  7140+120*(s-120)
                else
                  if s<123 then
                    7381
                  else
                    7503+123*(s-123)
              else
                if s<127 then
                  7750+125*(s-125)
                else
                  if s<128 then
                    8001
                  else
                    8128+128*(s-128)
            else
              if s<135 then
                if s<132 then
                  8385+130*(s-130)
                else
                  if s<133 then
                    8646
                  else
                    8778+133*(s-133)
              else
                if s<137 then
                  9045+135*(s-135)
                else
                  if s<138 then
                    9316
                  else
                    9453+138*(s-138)
          else
            if s<150 then
              if s<145 then
                if s<142 then
                  9730+140*(s-140)
                else
                  if s<143 then
                    10011
                  else
                    10153+143*(s-143)
              else
                if s<147 then
                  10440+145*(s-145)
                else
                  if s<148 then
                    10731
                  else
                    10878+148*(s-148)
            else
              if s<155 then
                if s<152 then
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
      if s<242 then
        if s<201 then
          if s<181 then
            if s<171 then
              if s<166 then
                if s<163 then
                  12880+1*(s-161)
                else
                  if s<164 then
                    12883
                  else
                    12886+4*(s-164)
              else
                if s<168 then
                  12895+6*(s-166)
                else
                  if s<169 then
                    12908
                  else
                    12916+9*(s-169)
            else
              if s<176 then
                if s<173 then
                  12935+11*(s-171)
                else
                  if s<174 then
                    12958
                  else
                    12971+14*(s-174)
              else
                if s<178 then
                  13000+16*(s-176)
                else
                  if s<179 then
                    13033
                  else
                    13051+19*(s-179)
          else
            if s<191 then
              if s<186 then
                if s<183 then
                  13090+21*(s-181)
                else
                  if s<184 then
                    13133
                  else
                    13156+24*(s-184)
              else
                if s<188 then
                  13205+26*(s-186)
                else
                  if s<189 then
                    13258
                  else
                    13286+29*(s-189)
            else
              if s<196 then
                if s<193 then
                  13345+31*(s-191)
                else
                  if s<194 then
                    13408
                  else
                    13441+34*(s-194)
              else
                if s<198 then
                  13510+36*(s-196)
                else
                  if s<199 then
                    13583
                  else
                    13621+39*(s-199)
        else
          if s<221 then
            if s<211 then
              if s<206 then
                if s<203 then
                  13700+41*(s-201)
                else
                  if s<204 then
                    13783
                  else
                    13826+44*(s-204)
              else
                if s<208 then
                  13915+46*(s-206)
                else
                  if s<209 then
                    14008
                  else
                    14056+49*(s-209)
            else
              if s<216 then
                if s<213 then
                  14155+51*(s-211)
                else
                  if s<214 then
                    14258
                  else
                    14311+54*(s-214)
              else
                if s<218 then
                  14420+56*(s-216)
                else
                  if s<219 then
                    14533
                  else
                    14591+59*(s-219)
          else
            if s<231 then
              if s<226 then
                if s<223 then
                  14710+61*(s-221)
                else
                  if s<224 then
                    14833
                  else
                    14896+64*(s-224)
              else
                if s<228 then
                  15025+66*(s-226)
                else
                  if s<229 then
                    15158
                  else
                    15226+69*(s-229)
            else
              if s<236 then
                if s<233 then
                  15365+71*(s-231)
                else
                  if s<234 then
                    15508
                  else
                    15581+74*(s-234)
              else
                if s<239 then
                  if s<237 then
                    15730
                  else
                    15806+77*(s-237)
                else
                  if s<240 then
                    15961
                  else
                    16040+80*(s-240)
      else
        if s<282 then
          if s<262 then
            if s<252 then
              if s<247 then
                if s<244 then
                  16201+82*(s-242)
                else
                  if s<245 then
                    16366
                  else
                    16450+85*(s-245)
              else
                if s<249 then
                  16621+87*(s-247)
                else
                  if s<250 then
                    16796
                  else
                    16885+90*(s-250)
            else
              if s<257 then
                if s<254 then
                  17066+92*(s-252)
                else
                  if s<255 then
                    17251
                  else
                    17345+95*(s-255)
              else
                if s<259 then
                  17536+97*(s-257)
                else
                  if s<260 then
                    17731
                  else
                    17830+100*(s-260)
          else
            if s<272 then
              if s<267 then
                if s<264 then
                  18031+102*(s-262)
                else
                  if s<265 then
                    18236
                  else
                    18340+105*(s-265)
              else
                if s<269 then
                  18551+107*(s-267)
                else
                  if s<270 then
                    18766
                  else
                    18875+110*(s-270)
            else
              if s<277 then
                if s<274 then
                  19096+112*(s-272)
                else
                  if s<275 then
                    19321
                  else
                    19435+115*(s-275)
              else
                if s<279 then
                  19666+117*(s-277)
                else
                  if s<280 then
                    19901
                  else
                    20020+120*(s-280)
        else
          if s<302 then
            if s<292 then
              if s<287 then
                if s<284 then
                  20261+122*(s-282)
                else
                  if s<285 then
                    20506
                  else
                    20630+125*(s-285)
              else
                if s<289 then
                  20881+127*(s-287)
                else
                  if s<290 then
                    21136
                  else
                    21265+130*(s-290)
            else
              if s<297 then
                if s<294 then
                  21526+132*(s-292)
                else
                  if s<295 then
                    21791
                  else
                    21925+135*(s-295)
              else
                if s<299 then
                  22196+137*(s-297)
                else
                  if s<300 then
                    22471
                  else
                    22610+140*(s-300)
          else
            if s<312 then
              if s<307 then
                if s<304 then
                  22891+142*(s-302)
                else
                  if s<305 then
                    23176
                  else
                    23320+145*(s-305)
              else
                if s<309 then
                  23611+147*(s-307)
                else
                  if s<310 then
                    23906
                  else
                    24055+150*(s-310)
            else
              if s<317 then
                if s<314 then
                  24356+152*(s-312)
                else
                  if s<315 then
                    24661
                  else
                    24815+155*(s-315)
              else
                if s<320 then
                  if s<318 then
                    25126
                  else
                    25283+158*(s-318)
                else
                  if s<321 then
                    25600
                  else
                    25760+161*(s-321)
  else
    if s<484 then
      if s<403 then
        if s<363 then
          if s<343 then
            if s<333 then
              if s<328 then
                if s<325 then
                  26111+86*(s-323)
                else
                  26284+87*(s-325)
              else
                26545+88*(s-328)
            else
              if s<338 then
                if s<335 then
                  26986+89*(s-333)
                else
                  if s<336 then
                    27164
                  else
                    27253+90*(s-336)
              else
                if s<340 then
                  27433+90*(s-338)
                else
                  27613+91*(s-340)
          else
            if s<353 then
              if s<348 then
                if s<345 then
                  27886+91*(s-343)
                else
                  28069+92*(s-345)
              else
                28345+93*(s-348)
            else
              if s<358 then
                if s<355 then
                  28811+94*(s-353)
                else
                  if s<356 then
                    28999
                  else
                    29093+95*(s-356)
              else
                if s<360 then
                  29283+95*(s-358)
                else
                  29473+96*(s-360)
        else
          if s<383 then
            if s<373 then
              if s<368 then
                if s<365 then
                  29761+96*(s-363)
                else
                  29954+97*(s-365)
              else
                30245+98*(s-368)
            else
              if s<378 then
                if s<375 then
                  30736+99*(s-373)
                else
                  if s<376 then
                    30934
                  else
                    31033+100*(s-376)
              else
                if s<380 then
                  31233+100*(s-378)
                else
                  31433+101*(s-380)
          else
            if s<393 then
              if s<388 then
                if s<385 then
                  31736+101*(s-383)
                else
                  31939+102*(s-385)
              else
                32245+103*(s-388)
            else
              if s<398 then
                if s<395 then
                  32761+104*(s-393)
                else
                  if s<396 then
                    32969
                  else
                    33073+105*(s-396)
              else
                if s<400 then
                  33283+105*(s-398)
                else
                  33493+106*(s-400)
      else
        if s<443 then
          if s<423 then
            if s<413 then
              if s<408 then
                if s<405 then
                  33811+106*(s-403)
                else
                  34024+107*(s-405)
              else
                34345+108*(s-408)
            else
              if s<418 then
                if s<415 then
                  34886+109*(s-413)
                else
                  if s<416 then
                    35104
                  else
                    35213+110*(s-416)
              else
                if s<420 then
                  35433+110*(s-418)
                else
                  35653+111*(s-420)
          else
            if s<433 then
              if s<428 then
                if s<425 then
                  35986+111*(s-423)
                else
                  36209+112*(s-425)
              else
                36545+113*(s-428)
            else
              if s<438 then
                if s<435 then
                  37111+114*(s-433)
                else
                  if s<436 then
                    37339
                  else
                    37453+115*(s-436)
              else
                if s<440 then
                  37683+115*(s-438)
                else
                  37913+116*(s-440)
        else
          if s<463 then
            if s<453 then
              if s<448 then
                if s<445 then
                  38261+116*(s-443)
                else
                  38494+117*(s-445)
              else
                38845+118*(s-448)
            else
              if s<458 then
                if s<455 then
                  39436+119*(s-453)
                else
                  if s<456 then
                    39674
                  else
                    39793+120*(s-456)
              else
                if s<460 then
                  40033+120*(s-458)
                else
                  40273+121*(s-460)
          else
            if s<473 then
              if s<468 then
                if s<465 then
                  40636+121*(s-463)
                else
                  40879+122*(s-465)
              else
                41245+123*(s-468)
            else
              if s<478 then
                if s<475 then
                  41861+124*(s-473)
                else
                  if s<476 then
                    42109
                  else
                    42233+125*(s-476)
              else
                if s<481 then
                  42483+125*(s-478)
                else
                  42859+126*(s-481)
    else
      if s<565 then
        if s<524 then
          if s<504 then
            if s<494 then
              if s<489 then
                43237+127*(s-484)
              else
                if s<491 then
                  43873+128*(s-489)
                else
                  if s<492 then
                    44129
                  else
                    44257+129*(s-492)
            else
              if s<499 then
                if s<496 then
                  44515+129*(s-494)
                else
                  44773+130*(s-496)
              else
                if s<501 then
                  45163+130*(s-499)
                else
                  45424+131*(s-501)
          else
            if s<514 then
              if s<509 then
                45817+132*(s-504)
              else
                if s<511 then
                  46478+133*(s-509)
                else
                  if s<512 then
                    46744
                  else
                    46877+134*(s-512)
            else
              if s<519 then
                if s<516 then
                  47145+134*(s-514)
                else
                  47413+135*(s-516)
              else
                if s<521 then
                  47818+135*(s-519)
                else
                  48089+136*(s-521)
        else
          if s<544 then
            if s<534 then
              if s<529 then
                48497+137*(s-524)
              else
                if s<531 then
                  49183+138*(s-529)
                else
                  if s<532 then
                    49459
                  else
                    49597+139*(s-532)
            else
              if s<539 then
                if s<536 then
                  49875+139*(s-534)
                else
                  50153+140*(s-536)
              else
                if s<541 then
                  50573+140*(s-539)
                else
                  50854+141*(s-541)
          else
            if s<554 then
              if s<549 then
                51277+142*(s-544)
              else
                if s<551 then
                  51988+143*(s-549)
                else
                  if s<552 then
                    52274
                  else
                    52417+144*(s-552)
            else
              if s<559 then
                if s<556 then
                  52705+144*(s-554)
                else
                  52993+145*(s-556)
              else
                if s<562 then
                  if s<560 then
                    53428
                  else
                    53573+146*(s-560)
                else
                  53865+146*(s-562)
      else
        if s<605 then
          if s<585 then
            if s<575 then
              if s<570 then
                if s<567 then
                  54304+147*(s-565)
                else
                  if s<568 then
                    54598
                  else
                    54745+148*(s-568)
              else
                if s<572 then
                  55041+148*(s-570)
                else
                  55337+149*(s-572)
            else
              if s<580 then
                if s<577 then
                  55784+149*(s-575)
                else
                  56083+150*(s-577)
              else
                56533+151*(s-580)
          else
            if s<595 then
              if s<590 then
                if s<587 then
                  57289+152*(s-585)
                else
                  if s<588 then
                    57593
                  else
                    57745+153*(s-588)
              else
                if s<592 then
                  58051+162*(s-590)
                else
                  58380+167*(s-592)
            else
              if s<600 then
                if s<597 then
                  58881+167*(s-595)
                else
                  59216+168*(s-597)
              else
                59720+169*(s-600)
        else
          if s<625 then
            if s<615 then
              if s<610 then
                if s<607 then
                  60565+170*(s-605)
                else
                  if s<608 then
                    60905
                  else
                    61075+171*(s-608)
              else
                if s<612 then
                  61416+171*(s-610)
                else
                  if s<613 then
                    61758
                  else
                    61930+171*(s-613)
            else
              if s<620 then
                if s<617 then
                  62273+172*(s-615)
                else
                  if s<618 then
                    62617
                  else
                    62790+172*(s-618)
              else
                if s<622 then
                  63135+173*(s-620)
                else
                  if s<623 then
                    63482
                  else
                    63656+173*(s-623)
          else
            if s<635 then
              if s<630 then
                if s<627 then
                  64003+175*(s-625)
                else
                  64352+175*(s-627)
              else
                if s<632 then
                  64877+176*(s-630)
                else
                  if s<633 then
                    65228
                  else
                    65404+177*(s-633)
            else
              if s<640 then
                if s<637 then
                  65757+177*(s-635)
                else
                  if s<638 then
                    66110
                  else
                    66288+177*(s-638)
              else
                if s<643 then
                  66642+178*(s-640)
                else
                  if s<644 then
                    67176
                  else
                    67355+178*(s-644)

private theorem slice_0 :
    FiniteBooleanRows.slice 646 32 (row 81 values) 0=true := by decide +kernel

private theorem slice_1 :
    FiniteBooleanRows.slice 646 32 (row 81 values) 1=true := by decide +kernel

private theorem slice_2 :
    FiniteBooleanRows.slice 646 32 (row 81 values) 2=true := by decide +kernel

private theorem slice_3 :
    FiniteBooleanRows.slice 646 32 (row 81 values) 3=true := by decide +kernel

private theorem slice_4 :
    FiniteBooleanRows.slice 646 32 (row 81 values) 4=true := by decide +kernel

private theorem slice_5 :
    FiniteBooleanRows.slice 646 32 (row 81 values) 5=true := by decide +kernel

private theorem slice_6 :
    FiniteBooleanRows.slice 646 32 (row 81 values) 6=true := by decide +kernel

private theorem slice_7 :
    FiniteBooleanRows.slice 646 32 (row 81 values) 7=true := by decide +kernel

private theorem slice_8 :
    FiniteBooleanRows.slice 646 32 (row 81 values) 8=true := by decide +kernel

private theorem slice_9 :
    FiniteBooleanRows.slice 646 32 (row 81 values) 9=true := by decide +kernel

private theorem slice_10 :
    FiniteBooleanRows.slice 646 32 (row 81 values) 10=true := by decide +kernel

private theorem slice_11 :
    FiniteBooleanRows.slice 646 32 (row 81 values) 11=true := by decide +kernel

private theorem slice_12 :
    FiniteBooleanRows.slice 646 32 (row 81 values) 12=true := by decide +kernel

private theorem slice_13 :
    FiniteBooleanRows.slice 646 32 (row 81 values) 13=true := by decide +kernel

private theorem slice_14 :
    FiniteBooleanRows.slice 646 32 (row 81 values) 14=true := by decide +kernel

private theorem slice_15 :
    FiniteBooleanRows.slice 646 32 (row 81 values) 15=true := by decide +kernel

private theorem slice_16 :
    FiniteBooleanRows.slice 646 32 (row 81 values) 16=true := by decide +kernel

private theorem slice_17 :
    FiniteBooleanRows.slice 646 32 (row 81 values) 17=true := by decide +kernel

private theorem slice_18 :
    FiniteBooleanRows.slice 646 32 (row 81 values) 18=true := by decide +kernel

private theorem slice_19 :
    FiniteBooleanRows.slice 646 32 (row 81 values) 19=true := by decide +kernel

private theorem slice_20 :
    FiniteBooleanRows.slice 646 32 (row 81 values) 20=true := by decide +kernel

private theorem rows : (List.range (order 81+1)).all (row 81 values)=true := by
  apply FiniteBooleanRows.of_slices (width := 32) (by decide)
  intro i within
  change i<21 at within
  have possible : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14
    ∨ i=15 ∨ i=16 ∨ i=17 ∨ i=18 ∨ i=19 ∨ i=20 := by omega
  rcases possible with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl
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

theorem profile : Nonempty (Profile 81) :=
  profile_from_rows 81 values rows (by decide +kernel)

#print axioms profile

end Erdos556External.Even47ProfileData81
