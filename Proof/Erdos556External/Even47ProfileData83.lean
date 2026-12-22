module
import all Erdos556External.Even47ProfileWitness
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini. Private profile certificate for the half-length 83. -/
namespace Erdos556External.Even47ProfileData83

open Erdos556External.Even47Numerics
open Erdos556External.Even47ProfileWitness
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def values (s : Nat) : Nat :=
  if s<331 then
    if s<165 then
      if s<82 then
        if s<41 then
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
          if s<61 then
            if s<51 then
              if s<46 then
                if s<43 then
                  820+41*(s-41)
                else
                  if s<44 then
                    903
                  else
                    946+44*(s-44)
              else
                if s<48 then
                  1035+46*(s-46)
                else
                  if s<49 then
                    1128
                  else
                    1176+49*(s-49)
            else
              if s<56 then
                if s<53 then
                  1275+51*(s-51)
                else
                  if s<54 then
                    1378
                  else
                    1431+54*(s-54)
              else
                if s<58 then
                  1540+56*(s-56)
                else
                  if s<59 then
                    1653
                  else
                    1711+59*(s-59)
          else
            if s<71 then
              if s<66 then
                if s<63 then
                  1830+61*(s-61)
                else
                  if s<64 then
                    1953
                  else
                    2016+64*(s-64)
              else
                if s<68 then
                  2145+66*(s-66)
                else
                  if s<69 then
                    2278
                  else
                    2346+69*(s-69)
            else
              if s<76 then
                if s<73 then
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
        if s<123 then
          if s<102 then
            if s<92 then
              if s<87 then
                if s<84 then
                  3321+82*(s-82)
                else
                  if s<85 then
                    3486
                  else
                    3570+85*(s-85)
              else
                if s<89 then
                  3741+87*(s-87)
                else
                  if s<90 then
                    3916
                  else
                    4005+90*(s-90)
            else
              if s<97 then
                if s<94 then
                  4186+92*(s-92)
                else
                  if s<95 then
                    4371
                  else
                    4465+95*(s-95)
              else
                if s<99 then
                  4656+97*(s-97)
                else
                  if s<100 then
                    4851
                  else
                    4950+100*(s-100)
          else
            if s<112 then
              if s<107 then
                if s<104 then
                  5151+102*(s-102)
                else
                  if s<105 then
                    5356
                  else
                    5460+105*(s-105)
              else
                if s<109 then
                  5671+107*(s-107)
                else
                  if s<110 then
                    5886
                  else
                    5995+110*(s-110)
            else
              if s<117 then
                if s<114 then
                  6216+112*(s-112)
                else
                  if s<115 then
                    6441
                  else
                    6555+115*(s-115)
              else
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
          if s<144 then
            if s<133 then
              if s<128 then
                if s<125 then
                  7503+123*(s-123)
                else
                  if s<126 then
                    7750
                  else
                    7875+126*(s-126)
              else
                if s<130 then
                  8128+128*(s-128)
                else
                  if s<131 then
                    8385
                  else
                    8515+131*(s-131)
            else
              if s<138 then
                if s<135 then
                  8778+133*(s-133)
                else
                  if s<136 then
                    9045
                  else
                    9180+136*(s-136)
              else
                if s<141 then
                  if s<139 then
                    9453
                  else
                    9591+139*(s-139)
                else
                  if s<142 then
                    9870
                  else
                    10011+142*(s-142)
          else
            if s<154 then
              if s<149 then
                if s<146 then
                  10296+144*(s-144)
                else
                  if s<147 then
                    10585
                  else
                    10731+147*(s-147)
              else
                if s<151 then
                  11026+149*(s-149)
                else
                  if s<152 then
                    11325
                  else
                    11476+152*(s-152)
            else
              if s<159 then
                if s<156 then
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
      if s<248 then
        if s<206 then
          if s<185 then
            if s<175 then
              if s<170 then
                if s<167 then
                  13530+1*(s-165)
                else
                  if s<168 then
                    13533
                  else
                    13536+4*(s-168)
              else
                if s<172 then
                  13545+6*(s-170)
                else
                  if s<173 then
                    13558
                  else
                    13566+9*(s-173)
            else
              if s<180 then
                if s<177 then
                  13585+11*(s-175)
                else
                  if s<178 then
                    13608
                  else
                    13621+14*(s-178)
              else
                if s<182 then
                  13650+16*(s-180)
                else
                  if s<183 then
                    13683
                  else
                    13701+19*(s-183)
          else
            if s<195 then
              if s<190 then
                if s<187 then
                  13740+21*(s-185)
                else
                  if s<188 then
                    13783
                  else
                    13806+24*(s-188)
              else
                if s<192 then
                  13855+26*(s-190)
                else
                  if s<193 then
                    13908
                  else
                    13936+29*(s-193)
            else
              if s<200 then
                if s<197 then
                  13995+31*(s-195)
                else
                  if s<198 then
                    14058
                  else
                    14091+34*(s-198)
              else
                if s<203 then
                  if s<201 then
                    14160
                  else
                    14196+37*(s-201)
                else
                  if s<204 then
                    14271
                  else
                    14310+40*(s-204)
        else
          if s<227 then
            if s<216 then
              if s<211 then
                if s<208 then
                  14391+42*(s-206)
                else
                  if s<209 then
                    14476
                  else
                    14520+45*(s-209)
              else
                if s<213 then
                  14611+47*(s-211)
                else
                  if s<214 then
                    14706
                  else
                    14755+50*(s-214)
            else
              if s<221 then
                if s<218 then
                  14856+52*(s-216)
                else
                  if s<219 then
                    14961
                  else
                    15015+55*(s-219)
              else
                if s<224 then
                  if s<222 then
                    15126
                  else
                    15183+58*(s-222)
                else
                  if s<225 then
                    15300
                  else
                    15360+61*(s-225)
          else
            if s<237 then
              if s<232 then
                if s<229 then
                  15483+63*(s-227)
                else
                  if s<230 then
                    15610
                  else
                    15675+66*(s-230)
              else
                if s<234 then
                  15808+68*(s-232)
                else
                  if s<235 then
                    15945
                  else
                    16015+71*(s-235)
            else
              if s<242 then
                if s<239 then
                  16158+73*(s-237)
                else
                  if s<240 then
                    16305
                  else
                    16380+76*(s-240)
              else
                if s<245 then
                  if s<243 then
                    16533
                  else
                    16611+79*(s-243)
                else
                  if s<246 then
                    16770
                  else
                    16851+82*(s-246)
      else
        if s<289 then
          if s<268 then
            if s<258 then
              if s<253 then
                if s<250 then
                  17016+84*(s-248)
                else
                  if s<251 then
                    17185
                  else
                    17271+87*(s-251)
              else
                if s<255 then
                  17446+89*(s-253)
                else
                  if s<256 then
                    17625
                  else
                    17716+92*(s-256)
            else
              if s<263 then
                if s<260 then
                  17901+94*(s-258)
                else
                  if s<261 then
                    18090
                  else
                    18186+97*(s-261)
              else
                if s<265 then
                  18381+99*(s-263)
                else
                  if s<266 then
                    18580
                  else
                    18681+102*(s-266)
          else
            if s<278 then
              if s<273 then
                if s<270 then
                  18886+104*(s-268)
                else
                  if s<271 then
                    19095
                  else
                    19201+107*(s-271)
              else
                if s<275 then
                  19416+109*(s-273)
                else
                  if s<276 then
                    19635
                  else
                    19746+112*(s-276)
            else
              if s<283 then
                if s<280 then
                  19971+114*(s-278)
                else
                  if s<281 then
                    20200
                  else
                    20316+117*(s-281)
              else
                if s<286 then
                  if s<284 then
                    20551
                  else
                    20670+120*(s-284)
                else
                  if s<287 then
                    20911
                  else
                    21033+123*(s-287)
        else
          if s<310 then
            if s<299 then
              if s<294 then
                if s<291 then
                  21280+125*(s-289)
                else
                  if s<292 then
                    21531
                  else
                    21658+128*(s-292)
              else
                if s<296 then
                  21915+130*(s-294)
                else
                  if s<297 then
                    22176
                  else
                    22308+133*(s-297)
            else
              if s<304 then
                if s<301 then
                  22575+135*(s-299)
                else
                  if s<302 then
                    22846
                  else
                    22983+138*(s-302)
              else
                if s<307 then
                  if s<305 then
                    23260
                  else
                    23400+141*(s-305)
                else
                  if s<308 then
                    23683
                  else
                    23826+144*(s-308)
          else
            if s<320 then
              if s<315 then
                if s<312 then
                  24115+146*(s-310)
                else
                  if s<313 then
                    24408
                  else
                    24556+149*(s-313)
              else
                if s<317 then
                  24855+151*(s-315)
                else
                  if s<318 then
                    25158
                  else
                    25311+154*(s-318)
            else
              if s<325 then
                if s<322 then
                  25620+156*(s-320)
                else
                  if s<323 then
                    25933
                  else
                    26091+159*(s-323)
              else
                if s<328 then
                  if s<326 then
                    26410
                  else
                    26571+162*(s-326)
                else
                  if s<329 then
                    26896
                  else
                    27060+165*(s-329)
  else
    if s<496 then
      if s<413 then
        if s<372 then
          if s<351 then
            if s<341 then
              if s<336 then
                if s<333 then
                  27411+88*(s-331)
                else
                  27588+89*(s-333)
              else
                27855+90*(s-336)
            else
              if s<346 then
                if s<343 then
                  28306+91*(s-341)
                else
                  if s<344 then
                    28488
                  else
                    28579+92*(s-344)
              else
                if s<348 then
                  28763+92*(s-346)
                else
                  28947+93*(s-348)
          else
            if s<361 then
              if s<356 then
                if s<353 then
                  29226+93*(s-351)
                else
                  29413+94*(s-353)
              else
                29695+95*(s-356)
            else
              if s<366 then
                if s<363 then
                  30171+96*(s-361)
                else
                  if s<364 then
                    30363
                  else
                    30459+97*(s-364)
              else
                if s<369 then
                  30653+97*(s-366)
                else
                  30945+98*(s-369)
        else
          if s<392 then
            if s<382 then
              if s<377 then
                31239+99*(s-372)
              else
                if s<379 then
                  31735+100*(s-377)
                else
                  if s<380 then
                    31935
                  else
                    32035+101*(s-380)
            else
              if s<387 then
                if s<384 then
                  32237+101*(s-382)
                else
                  32439+102*(s-384)
              else
                if s<389 then
                  32745+102*(s-387)
                else
                  32950+103*(s-389)
          else
            if s<402 then
              if s<397 then
                33259+104*(s-392)
              else
                if s<399 then
                  33780+105*(s-397)
                else
                  if s<400 then
                    33990
                  else
                    34095+106*(s-400)
            else
              if s<407 then
                if s<404 then
                  34307+106*(s-402)
                else
                  34519+107*(s-404)
              else
                if s<410 then
                  if s<408 then
                    34840
                  else
                    34947+108*(s-408)
                else
                  35163+108*(s-410)
      else
        if s<454 then
          if s<433 then
            if s<423 then
              if s<418 then
                if s<415 then
                  35488+109*(s-413)
                else
                  if s<416 then
                    35706
                  else
                    35815+110*(s-416)
              else
                if s<420 then
                  36035+110*(s-418)
                else
                  36255+111*(s-420)
            else
              if s<428 then
                if s<425 then
                  36588+111*(s-423)
                else
                  36811+112*(s-425)
              else
                37147+113*(s-428)
          else
            if s<443 then
              if s<438 then
                if s<435 then
                  37713+114*(s-433)
                else
                  if s<436 then
                    37941
                  else
                    38055+115*(s-436)
              else
                if s<440 then
                  38285+115*(s-438)
                else
                  38515+116*(s-440)
            else
              if s<448 then
                if s<445 then
                  38863+116*(s-443)
                else
                  39096+117*(s-445)
              else
                if s<451 then
                  39447+118*(s-448)
                else
                  if s<452 then
                    39801
                  else
                    39919+119*(s-452)
        else
          if s<475 then
            if s<464 then
              if s<459 then
                if s<456 then
                  40157+119*(s-454)
                else
                  40395+120*(s-456)
              else
                if s<461 then
                  40755+120*(s-459)
                else
                  40996+121*(s-461)
            else
              if s<469 then
                41359+122*(s-464)
              else
                if s<472 then
                  41970+123*(s-469)
                else
                  42339+124*(s-472)
          else
            if s<485 then
              if s<480 then
                if s<477 then
                  42711+124*(s-475)
                else
                  42960+125*(s-477)
              else
                43335+126*(s-480)
            else
              if s<490 then
                if s<487 then
                  43966+127*(s-485)
                else
                  if s<488 then
                    44220
                  else
                    44347+128*(s-488)
              else
                if s<493 then
                  44603+128*(s-490)
                else
                  44988+129*(s-493)
    else
      if s<579 then
        if s<537 then
          if s<516 then
            if s<506 then
              if s<501 then
                45375+130*(s-496)
              else
                if s<503 then
                  46026+131*(s-501)
                else
                  if s<504 then
                    46288
                  else
                    46419+132*(s-504)
            else
              if s<511 then
                if s<508 then
                  46683+132*(s-506)
                else
                  46947+133*(s-508)
              else
                if s<513 then
                  47346+133*(s-511)
                else
                  47613+134*(s-513)
          else
            if s<526 then
              if s<521 then
                48015+135*(s-516)
              else
                if s<523 then
                  48691+136*(s-521)
                else
                  if s<524 then
                    48963
                  else
                    49099+137*(s-524)
            else
              if s<531 then
                if s<528 then
                  49373+137*(s-526)
                else
                  49647+138*(s-528)
              else
                if s<534 then
                  if s<532 then
                    50061
                  else
                    50199+139*(s-532)
                else
                  50477+139*(s-534)
        else
          if s<558 then
            if s<547 then
              if s<542 then
                if s<539 then
                  50895+140*(s-537)
                else
                  if s<540 then
                    51175
                  else
                    51315+141*(s-540)
              else
                if s<544 then
                  51597+141*(s-542)
                else
                  51879+142*(s-544)
            else
              if s<552 then
                if s<549 then
                  52305+142*(s-547)
                else
                  52590+143*(s-549)
              else
                if s<555 then
                  53019+144*(s-552)
                else
                  if s<556 then
                    53451
                  else
                    53595+145*(s-556)
          else
            if s<568 then
              if s<563 then
                if s<560 then
                  53885+145*(s-558)
                else
                  54175+146*(s-560)
              else
                if s<565 then
                  54613+146*(s-563)
                else
                  54906+147*(s-565)
            else
              if s<573 then
                55347+148*(s-568)
              else
                if s<576 then
                  56088+149*(s-573)
                else
                  56535+150*(s-576)
      else
        if s<620 then
          if s<599 then
            if s<589 then
              if s<584 then
                if s<581 then
                  56985+150*(s-579)
                else
                  57286+151*(s-581)
              else
                57739+152*(s-584)
            else
              if s<594 then
                if s<591 then
                  58500+153*(s-589)
                else
                  if s<592 then
                    58806
                  else
                    58959+154*(s-592)
              else
                if s<596 then
                  59267+154*(s-594)
                else
                  59575+155*(s-596)
          else
            if s<609 then
              if s<604 then
                if s<601 then
                  60040+155*(s-599)
                else
                  if s<602 then
                    60351
                  else
                    60517+169*(s-602)
              else
                if s<606 then
                  60857+170*(s-604)
                else
                  61197+171*(s-606)
            else
              if s<614 then
                if s<611 then
                  61710+171*(s-609)
                else
                  62053+172*(s-611)
              else
                62569+173*(s-614)
        else
          if s<641 then
            if s<630 then
              if s<625 then
                if s<622 then
                  63608+174*(s-620)
                else
                  if s<623 then
                    63956
                  else
                    64130+175*(s-623)
              else
                if s<627 then
                  64480+175*(s-625)
                else
                  64830+176*(s-627)
            else
              if s<635 then
                if s<632 then
                  65358+176*(s-630)
                else
                  65710+177*(s-632)
              else
                if s<638 then
                  if s<636 then
                    66241
                  else
                    66418+178*(s-636)
                else
                  66774+178*(s-638)
          else
            if s<651 then
              if s<646 then
                if s<643 then
                  67309+178*(s-641)
                else
                  if s<644 then
                    67666
                  else
                    67846+179*(s-644)
              else
                if s<648 then
                  68205+180*(s-646)
                else
                  if s<649 then
                    68565
                  else
                    68745+181*(s-649)
            else
              if s<656 then
                if s<653 then
                  69106+181*(s-651)
                else
                  if s<654 then
                    69469
                  else
                    69650+182*(s-654)
              else
                if s<659 then
                  if s<657 then
                    70014
                  else
                    70196+183*(s-657)
                else
                  70561+183*(s-659)

private theorem slice_0 :
    FiniteBooleanRows.slice 662 32 (row 83 values) 0=true := by decide +kernel

private theorem slice_1 :
    FiniteBooleanRows.slice 662 32 (row 83 values) 1=true := by decide +kernel

private theorem slice_2 :
    FiniteBooleanRows.slice 662 32 (row 83 values) 2=true := by decide +kernel

private theorem slice_3 :
    FiniteBooleanRows.slice 662 32 (row 83 values) 3=true := by decide +kernel

private theorem slice_4 :
    FiniteBooleanRows.slice 662 32 (row 83 values) 4=true := by decide +kernel

private theorem slice_5 :
    FiniteBooleanRows.slice 662 32 (row 83 values) 5=true := by decide +kernel

private theorem slice_6 :
    FiniteBooleanRows.slice 662 32 (row 83 values) 6=true := by decide +kernel

private theorem slice_7 :
    FiniteBooleanRows.slice 662 32 (row 83 values) 7=true := by decide +kernel

private theorem slice_8 :
    FiniteBooleanRows.slice 662 32 (row 83 values) 8=true := by decide +kernel

private theorem slice_9 :
    FiniteBooleanRows.slice 662 32 (row 83 values) 9=true := by decide +kernel

private theorem slice_10 :
    FiniteBooleanRows.slice 662 32 (row 83 values) 10=true := by decide +kernel

private theorem slice_11 :
    FiniteBooleanRows.slice 662 32 (row 83 values) 11=true := by decide +kernel

private theorem slice_12 :
    FiniteBooleanRows.slice 662 32 (row 83 values) 12=true := by decide +kernel

private theorem slice_13 :
    FiniteBooleanRows.slice 662 32 (row 83 values) 13=true := by decide +kernel

private theorem slice_14 :
    FiniteBooleanRows.slice 662 32 (row 83 values) 14=true := by decide +kernel

private theorem slice_15 :
    FiniteBooleanRows.slice 662 32 (row 83 values) 15=true := by decide +kernel

private theorem slice_16 :
    FiniteBooleanRows.slice 662 32 (row 83 values) 16=true := by decide +kernel

private theorem slice_17 :
    FiniteBooleanRows.slice 662 32 (row 83 values) 17=true := by decide +kernel

private theorem slice_18 :
    FiniteBooleanRows.slice 662 32 (row 83 values) 18=true := by decide +kernel

private theorem slice_19 :
    FiniteBooleanRows.slice 662 32 (row 83 values) 19=true := by decide +kernel

private theorem slice_20 :
    FiniteBooleanRows.slice 662 32 (row 83 values) 20=true := by decide +kernel

private theorem rows : (List.range (order 83+1)).all (row 83 values)=true := by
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

theorem profile : Nonempty (Profile 83) :=
  profile_from_rows 83 values rows (by decide +kernel)

#print axioms profile

end Erdos556External.Even47ProfileData83
