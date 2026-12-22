module
import all Erdos556External.Even47ProfileWitness
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini. Private profile certificate for the half-length 82. -/
namespace Erdos556External.Even47ProfileData82

open Erdos556External.Even47Numerics
open Erdos556External.Even47ProfileWitness
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def values (s : Nat) : Nat :=
  if s<327 then
    if s<163 then
      if s<81 then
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
        if s<122 then
          if s<101 then
            if s<91 then
              if s<86 then
                if s<83 then
                  3240+81*(s-81)
                else
                  if s<84 then
                    3403
                  else
                    3486+84*(s-84)
              else
                if s<88 then
                  3655+86*(s-86)
                else
                  if s<89 then
                    3828
                  else
                    3916+89*(s-89)
            else
              if s<96 then
                if s<93 then
                  4095+91*(s-91)
                else
                  if s<94 then
                    4278
                  else
                    4371+94*(s-94)
              else
                if s<98 then
                  4560+96*(s-96)
                else
                  if s<99 then
                    4753
                  else
                    4851+99*(s-99)
          else
            if s<111 then
              if s<106 then
                if s<103 then
                  5050+101*(s-101)
                else
                  if s<104 then
                    5253
                  else
                    5356+104*(s-104)
              else
                if s<108 then
                  5565+106*(s-106)
                else
                  if s<109 then
                    5778
                  else
                    5886+109*(s-109)
            else
              if s<116 then
                if s<113 then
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
                  if s<120 then
                    7021
                  else
                    7140+120*(s-120)
        else
          if s<142 then
            if s<132 then
              if s<127 then
                if s<124 then
                  7381+122*(s-122)
                else
                  if s<125 then
                    7626
                  else
                    7750+125*(s-125)
              else
                if s<129 then
                  8001+127*(s-127)
                else
                  if s<130 then
                    8256
                  else
                    8385+130*(s-130)
            else
              if s<137 then
                if s<134 then
                  8646+132*(s-132)
                else
                  if s<135 then
                    8911
                  else
                    9045+135*(s-135)
              else
                if s<139 then
                  9316+137*(s-137)
                else
                  if s<140 then
                    9591
                  else
                    9730+140*(s-140)
          else
            if s<152 then
              if s<147 then
                if s<144 then
                  10011+142*(s-142)
                else
                  if s<145 then
                    10296
                  else
                    10440+145*(s-145)
              else
                if s<149 then
                  10731+147*(s-147)
                else
                  if s<150 then
                    11026
                  else
                    11175+150*(s-150)
            else
              if s<157 then
                if s<154 then
                  11476+152*(s-152)
                else
                  if s<155 then
                    11781
                  else
                    11935+155*(s-155)
              else
                if s<160 then
                  if s<158 then
                    12246
                  else
                    12403+158*(s-158)
                else
                  if s<161 then
                    12720
                  else
                    12880+161*(s-161)
    else
      if s<245 then
        if s<204 then
          if s<183 then
            if s<173 then
              if s<168 then
                if s<165 then
                  13203+1*(s-163)
                else
                  if s<166 then
                    13206
                  else
                    13209+4*(s-166)
              else
                if s<170 then
                  13218+6*(s-168)
                else
                  if s<171 then
                    13231
                  else
                    13239+9*(s-171)
            else
              if s<178 then
                if s<175 then
                  13258+11*(s-173)
                else
                  if s<176 then
                    13281
                  else
                    13294+14*(s-176)
              else
                if s<180 then
                  13323+16*(s-178)
                else
                  if s<181 then
                    13356
                  else
                    13374+19*(s-181)
          else
            if s<193 then
              if s<188 then
                if s<185 then
                  13413+21*(s-183)
                else
                  if s<186 then
                    13456
                  else
                    13479+24*(s-186)
              else
                if s<190 then
                  13528+26*(s-188)
                else
                  if s<191 then
                    13581
                  else
                    13609+29*(s-191)
            else
              if s<198 then
                if s<195 then
                  13668+31*(s-193)
                else
                  if s<196 then
                    13731
                  else
                    13764+34*(s-196)
              else
                if s<201 then
                  if s<199 then
                    13833
                  else
                    13869+37*(s-199)
                else
                  if s<202 then
                    13944
                  else
                    13983+40*(s-202)
        else
          if s<224 then
            if s<214 then
              if s<209 then
                if s<206 then
                  14064+42*(s-204)
                else
                  if s<207 then
                    14149
                  else
                    14193+45*(s-207)
              else
                if s<211 then
                  14284+47*(s-209)
                else
                  if s<212 then
                    14379
                  else
                    14428+50*(s-212)
            else
              if s<219 then
                if s<216 then
                  14529+52*(s-214)
                else
                  if s<217 then
                    14634
                  else
                    14688+55*(s-217)
              else
                if s<221 then
                  14799+57*(s-219)
                else
                  if s<222 then
                    14914
                  else
                    14973+60*(s-222)
          else
            if s<234 then
              if s<229 then
                if s<226 then
                  15094+62*(s-224)
                else
                  if s<227 then
                    15219
                  else
                    15283+65*(s-227)
              else
                if s<231 then
                  15414+67*(s-229)
                else
                  if s<232 then
                    15549
                  else
                    15618+70*(s-232)
            else
              if s<239 then
                if s<236 then
                  15759+72*(s-234)
                else
                  if s<237 then
                    15904
                  else
                    15978+75*(s-237)
              else
                if s<242 then
                  if s<240 then
                    16129
                  else
                    16206+78*(s-240)
                else
                  if s<243 then
                    16363
                  else
                    16443+81*(s-243)
      else
        if s<286 then
          if s<265 then
            if s<255 then
              if s<250 then
                if s<247 then
                  16606+83*(s-245)
                else
                  if s<248 then
                    16773
                  else
                    16858+86*(s-248)
              else
                if s<252 then
                  17031+88*(s-250)
                else
                  if s<253 then
                    17208
                  else
                    17298+91*(s-253)
            else
              if s<260 then
                if s<257 then
                  17481+93*(s-255)
                else
                  if s<258 then
                    17668
                  else
                    17763+96*(s-258)
              else
                if s<262 then
                  17956+98*(s-260)
                else
                  if s<263 then
                    18153
                  else
                    18253+101*(s-263)
          else
            if s<275 then
              if s<270 then
                if s<267 then
                  18456+103*(s-265)
                else
                  if s<268 then
                    18663
                  else
                    18768+106*(s-268)
              else
                if s<272 then
                  18981+108*(s-270)
                else
                  if s<273 then
                    19198
                  else
                    19308+111*(s-273)
            else
              if s<280 then
                if s<277 then
                  19531+113*(s-275)
                else
                  if s<278 then
                    19758
                  else
                    19873+116*(s-278)
              else
                if s<283 then
                  if s<281 then
                    20106
                  else
                    20224+119*(s-281)
                else
                  if s<284 then
                    20463
                  else
                    20584+122*(s-284)
        else
          if s<306 then
            if s<296 then
              if s<291 then
                if s<288 then
                  20829+124*(s-286)
                else
                  if s<289 then
                    21078
                  else
                    21204+127*(s-289)
              else
                if s<293 then
                  21459+129*(s-291)
                else
                  if s<294 then
                    21718
                  else
                    21849+132*(s-294)
            else
              if s<301 then
                if s<298 then
                  22114+134*(s-296)
                else
                  if s<299 then
                    22383
                  else
                    22519+137*(s-299)
              else
                if s<303 then
                  22794+139*(s-301)
                else
                  if s<304 then
                    23073
                  else
                    23214+142*(s-304)
          else
            if s<316 then
              if s<311 then
                if s<308 then
                  23499+144*(s-306)
                else
                  if s<309 then
                    23788
                  else
                    23934+147*(s-309)
              else
                if s<313 then
                  24229+149*(s-311)
                else
                  if s<314 then
                    24528
                  else
                    24679+152*(s-314)
            else
              if s<321 then
                if s<318 then
                  24984+154*(s-316)
                else
                  if s<319 then
                    25293
                  else
                    25449+157*(s-319)
              else
                if s<324 then
                  if s<322 then
                    25764
                  else
                    25923+160*(s-322)
                else
                  if s<325 then
                    26244
                  else
                    26406+163*(s-325)
  else
    if s<490 then
      if s<408 then
        if s<367 then
          if s<347 then
            if s<337 then
              if s<332 then
                if s<329 then
                  26757+87*(s-327)
                else
                  26932+88*(s-329)
              else
                27196+89*(s-332)
            else
              if s<342 then
                if s<339 then
                  27642+90*(s-337)
                else
                  if s<340 then
                    27822
                  else
                    27912+91*(s-340)
              else
                if s<344 then
                  28094+91*(s-342)
                else
                  28276+92*(s-344)
          else
            if s<357 then
              if s<352 then
                if s<349 then
                  28552+92*(s-347)
                else
                  28737+93*(s-349)
              else
                29016+94*(s-352)
            else
              if s<362 then
                if s<359 then
                  29487+95*(s-357)
                else
                  if s<360 then
                    29677
                  else
                    29772+96*(s-360)
              else
                if s<364 then
                  29964+96*(s-362)
                else
                  30156+97*(s-364)
        else
          if s<387 then
            if s<377 then
              if s<372 then
                if s<369 then
                  30447+97*(s-367)
                else
                  30642+98*(s-369)
              else
                30936+99*(s-372)
            else
              if s<382 then
                if s<379 then
                  31432+100*(s-377)
                else
                  if s<380 then
                    31632
                  else
                    31732+101*(s-380)
              else
                if s<384 then
                  31934+101*(s-382)
                else
                  32136+102*(s-384)
          else
            if s<397 then
              if s<392 then
                if s<389 then
                  32442+102*(s-387)
                else
                  32647+103*(s-389)
              else
                32956+104*(s-392)
            else
              if s<402 then
                if s<399 then
                  33477+105*(s-397)
                else
                  if s<400 then
                    33687
                  else
                    33792+106*(s-400)
              else
                if s<405 then
                  34004+106*(s-402)
                else
                  34323+107*(s-405)
      else
        if s<449 then
          if s<428 then
            if s<418 then
              if s<413 then
                34644+108*(s-408)
              else
                if s<415 then
                  35185+109*(s-413)
                else
                  if s<416 then
                    35403
                  else
                    35512+110*(s-416)
            else
              if s<423 then
                if s<420 then
                  35732+110*(s-418)
                else
                  35952+111*(s-420)
              else
                if s<425 then
                  36285+111*(s-423)
                else
                  36508+112*(s-425)
          else
            if s<438 then
              if s<433 then
                36844+113*(s-428)
              else
                if s<435 then
                  37410+114*(s-433)
                else
                  if s<436 then
                    37638
                  else
                    37752+115*(s-436)
            else
              if s<443 then
                if s<440 then
                  37982+115*(s-438)
                else
                  38212+116*(s-440)
              else
                if s<446 then
                  if s<444 then
                    38560
                  else
                    38676+117*(s-444)
                else
                  38910+117*(s-446)
        else
          if s<469 then
            if s<459 then
              if s<454 then
                if s<451 then
                  39262+118*(s-449)
                else
                  if s<452 then
                    39498
                  else
                    39616+119*(s-452)
              else
                if s<456 then
                  39854+119*(s-454)
                else
                  40092+120*(s-456)
            else
              if s<464 then
                if s<461 then
                  40452+120*(s-459)
                else
                  40693+121*(s-461)
              else
                41056+122*(s-464)
          else
            if s<479 then
              if s<474 then
                if s<471 then
                  41667+123*(s-469)
                else
                  if s<472 then
                    41913
                  else
                    42036+124*(s-472)
              else
                if s<476 then
                  42284+124*(s-474)
                else
                  42532+125*(s-476)
            else
              if s<484 then
                if s<481 then
                  42907+125*(s-479)
                else
                  43158+126*(s-481)
              else
                if s<487 then
                  43536+127*(s-484)
                else
                  if s<488 then
                    43917
                  else
                    44044+128*(s-488)
    else
      if s<572 then
        if s<531 then
          if s<510 then
            if s<500 then
              if s<495 then
                if s<492 then
                  44300+128*(s-490)
                else
                  44556+129*(s-492)
              else
                if s<497 then
                  44943+129*(s-495)
                else
                  45202+130*(s-497)
            else
              if s<505 then
                45592+131*(s-500)
              else
                if s<507 then
                  46248+132*(s-505)
                else
                  if s<508 then
                    46512
                  else
                    46644+133*(s-508)
          else
            if s<520 then
              if s<515 then
                if s<512 then
                  46910+133*(s-510)
                else
                  47176+134*(s-512)
              else
                if s<517 then
                  47578+134*(s-515)
                else
                  47847+135*(s-517)
            else
              if s<525 then
                48252+136*(s-520)
              else
                if s<528 then
                  48933+137*(s-525)
                else
                  49344+138*(s-528)
        else
          if s<551 then
            if s<541 then
              if s<536 then
                if s<533 then
                  49758+138*(s-531)
                else
                  50035+139*(s-533)
              else
                50452+140*(s-536)
            else
              if s<546 then
                if s<543 then
                  51153+141*(s-541)
                else
                  if s<544 then
                    51435
                  else
                    51576+142*(s-544)
              else
                if s<548 then
                  51860+142*(s-546)
                else
                  52144+143*(s-548)
          else
            if s<561 then
              if s<556 then
                if s<553 then
                  52573+143*(s-551)
                else
                  52860+144*(s-553)
              else
                53292+145*(s-556)
            else
              if s<566 then
                if s<563 then
                  54018+146*(s-561)
                else
                  if s<564 then
                    54310
                  else
                    54456+147*(s-564)
              else
                if s<569 then
                  54750+147*(s-566)
                else
                  55192+148*(s-569)
      else
        if s<613 then
          if s<592 then
            if s<582 then
              if s<577 then
                55636+149*(s-572)
              else
                if s<579 then
                  56382+150*(s-577)
                else
                  if s<580 then
                    56682
                  else
                    56832+151*(s-580)
            else
              if s<587 then
                if s<584 then
                  57134+151*(s-582)
                else
                  57436+152*(s-584)
              else
                if s<589 then
                  57892+152*(s-587)
                else
                  58197+153*(s-589)
          else
            if s<602 then
              if s<597 then
                if s<594 then
                  58656+154*(s-592)
                else
                  if s<595 then
                    58964
                  else
                    59118+157*(s-595)
              else
                if s<599 then
                  59443+169*(s-597)
                else
                  59780+169*(s-599)
            else
              if s<607 then
                if s<604 then
                  60287+170*(s-602)
                else
                  60626+170*(s-604)
              else
                if s<610 then
                  61136+171*(s-607)
                else
                  if s<611 then
                    61649
                  else
                    61820+172*(s-611)
        else
          if s<633 then
            if s<623 then
              if s<618 then
                if s<615 then
                  62163+172*(s-613)
                else
                  if s<616 then
                    62507
                  else
                    62680+172*(s-616)
              else
                if s<620 then
                  63025+173*(s-618)
                else
                  if s<621 then
                    63372
                  else
                    63545+174*(s-621)
            else
              if s<628 then
                if s<625 then
                  63893+174*(s-623)
                else
                  if s<626 then
                    64242
                  else
                    64416+175*(s-626)
              else
                if s<630 then
                  64766+176*(s-628)
                else
                  65117+176*(s-630)
          else
            if s<643 then
              if s<638 then
                if s<635 then
                  65646+176*(s-633)
                else
                  65999+177*(s-635)
              else
                if s<640 then
                  66531+177*(s-638)
                else
                  if s<641 then
                    66886
                  else
                    67064+179*(s-641)
            else
              if s<648 then
                if s<645 then
                  67421+179*(s-643)
                else
                  if s<646 then
                    67779
                  else
                    67958+180*(s-646)
              else
                if s<651 then
                  68318+180*(s-648)
                else
                  68858+181*(s-651)

private theorem slice_0 :
    FiniteBooleanRows.slice 654 32 (row 82 values) 0=true := by decide +kernel

private theorem slice_1 :
    FiniteBooleanRows.slice 654 32 (row 82 values) 1=true := by decide +kernel

private theorem slice_2 :
    FiniteBooleanRows.slice 654 32 (row 82 values) 2=true := by decide +kernel

private theorem slice_3 :
    FiniteBooleanRows.slice 654 32 (row 82 values) 3=true := by decide +kernel

private theorem slice_4 :
    FiniteBooleanRows.slice 654 32 (row 82 values) 4=true := by decide +kernel

private theorem slice_5 :
    FiniteBooleanRows.slice 654 32 (row 82 values) 5=true := by decide +kernel

private theorem slice_6 :
    FiniteBooleanRows.slice 654 32 (row 82 values) 6=true := by decide +kernel

private theorem slice_7 :
    FiniteBooleanRows.slice 654 32 (row 82 values) 7=true := by decide +kernel

private theorem slice_8 :
    FiniteBooleanRows.slice 654 32 (row 82 values) 8=true := by decide +kernel

private theorem slice_9 :
    FiniteBooleanRows.slice 654 32 (row 82 values) 9=true := by decide +kernel

private theorem slice_10 :
    FiniteBooleanRows.slice 654 32 (row 82 values) 10=true := by decide +kernel

private theorem slice_11 :
    FiniteBooleanRows.slice 654 32 (row 82 values) 11=true := by decide +kernel

private theorem slice_12 :
    FiniteBooleanRows.slice 654 32 (row 82 values) 12=true := by decide +kernel

private theorem slice_13 :
    FiniteBooleanRows.slice 654 32 (row 82 values) 13=true := by decide +kernel

private theorem slice_14 :
    FiniteBooleanRows.slice 654 32 (row 82 values) 14=true := by decide +kernel

private theorem slice_15 :
    FiniteBooleanRows.slice 654 32 (row 82 values) 15=true := by decide +kernel

private theorem slice_16 :
    FiniteBooleanRows.slice 654 32 (row 82 values) 16=true := by decide +kernel

private theorem slice_17 :
    FiniteBooleanRows.slice 654 32 (row 82 values) 17=true := by decide +kernel

private theorem slice_18 :
    FiniteBooleanRows.slice 654 32 (row 82 values) 18=true := by decide +kernel

private theorem slice_19 :
    FiniteBooleanRows.slice 654 32 (row 82 values) 19=true := by decide +kernel

private theorem slice_20 :
    FiniteBooleanRows.slice 654 32 (row 82 values) 20=true := by decide +kernel

private theorem rows : (List.range (order 82+1)).all (row 82 values)=true := by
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

theorem profile : Nonempty (Profile 82) :=
  profile_from_rows 82 values rows (by decide +kernel)

#print axioms profile

end Erdos556External.Even47ProfileData82
