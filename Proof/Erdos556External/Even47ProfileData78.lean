module
import all Erdos556External.Even47ProfileWitness
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini. Private profile certificate for the half-length 78. -/
namespace Erdos556External.Even47ProfileData78

open Erdos556External.Even47Numerics
open Erdos556External.Even47ProfileWitness
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def values (s : Nat) : Nat :=
  if s<311 then
    if s<155 then
      if s<77 then
        if s<38 then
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
            if s<28 then
              if s<23 then
                if s<21 then
                  171+19*(s-19)
                else
                  210+21*(s-21)
              else
                if s<25 then
                  253+23*(s-23)
                else
                  if s<26 then
                    300
                  else
                    325+26*(s-26)
            else
              if s<33 then
                if s<30 then
                  378+28*(s-28)
                else
                  if s<31 then
                    435
                  else
                    465+31*(s-31)
              else
                if s<35 then
                  528+33*(s-33)
                else
                  if s<36 then
                    595
                  else
                    630+36*(s-36)
        else
          if s<57 then
            if s<47 then
              if s<42 then
                if s<40 then
                  703+38*(s-38)
                else
                  780+40*(s-40)
              else
                if s<44 then
                  861+42*(s-42)
                else
                  if s<45 then
                    946
                  else
                    990+45*(s-45)
            else
              if s<52 then
                if s<49 then
                  1081+47*(s-47)
                else
                  if s<50 then
                    1176
                  else
                    1225+50*(s-50)
              else
                if s<54 then
                  1326+52*(s-52)
                else
                  if s<55 then
                    1431
                  else
                    1485+55*(s-55)
          else
            if s<67 then
              if s<62 then
                if s<59 then
                  1596+57*(s-57)
                else
                  if s<60 then
                    1711
                  else
                    1770+60*(s-60)
              else
                if s<64 then
                  1891+62*(s-62)
                else
                  if s<65 then
                    2016
                  else
                    2080+65*(s-65)
            else
              if s<72 then
                if s<69 then
                  2211+67*(s-67)
                else
                  if s<70 then
                    2346
                  else
                    2415+70*(s-70)
              else
                if s<74 then
                  2556+72*(s-72)
                else
                  if s<75 then
                    2701
                  else
                    2775+75*(s-75)
      else
        if s<116 then
          if s<96 then
            if s<86 then
              if s<81 then
                if s<79 then
                  2926+77*(s-77)
                else
                  3081+79*(s-79)
              else
                if s<83 then
                  3240+81*(s-81)
                else
                  if s<84 then
                    3403
                  else
                    3486+84*(s-84)
            else
              if s<91 then
                if s<88 then
                  3655+86*(s-86)
                else
                  if s<89 then
                    3828
                  else
                    3916+89*(s-89)
              else
                if s<93 then
                  4095+91*(s-91)
                else
                  if s<94 then
                    4278
                  else
                    4371+94*(s-94)
          else
            if s<106 then
              if s<101 then
                if s<98 then
                  4560+96*(s-96)
                else
                  if s<99 then
                    4753
                  else
                    4851+99*(s-99)
              else
                if s<103 then
                  5050+101*(s-101)
                else
                  if s<104 then
                    5253
                  else
                    5356+104*(s-104)
            else
              if s<111 then
                if s<108 then
                  5565+106*(s-106)
                else
                  if s<109 then
                    5778
                  else
                    5886+109*(s-109)
              else
                if s<113 then
                  6105+111*(s-111)
                else
                  if s<114 then
                    6328
                  else
                    6441+114*(s-114)
        else
          if s<135 then
            if s<125 then
              if s<120 then
                if s<118 then
                  6670+116*(s-116)
                else
                  6903+118*(s-118)
              else
                if s<122 then
                  7140+120*(s-120)
                else
                  if s<123 then
                    7381
                  else
                    7503+123*(s-123)
            else
              if s<130 then
                if s<127 then
                  7750+125*(s-125)
                else
                  if s<128 then
                    8001
                  else
                    8128+128*(s-128)
              else
                if s<132 then
                  8385+130*(s-130)
                else
                  if s<133 then
                    8646
                  else
                    8778+133*(s-133)
          else
            if s<145 then
              if s<140 then
                if s<137 then
                  9045+135*(s-135)
                else
                  if s<138 then
                    9316
                  else
                    9453+138*(s-138)
              else
                if s<142 then
                  9730+140*(s-140)
                else
                  if s<143 then
                    10011
                  else
                    10153+143*(s-143)
            else
              if s<150 then
                if s<147 then
                  10440+145*(s-145)
                else
                  if s<148 then
                    10731
                  else
                    10878+148*(s-148)
              else
                if s<152 then
                  11175+150*(s-150)
                else
                  if s<153 then
                    11476
                  else
                    11628+153*(s-153)
    else
      if s<233 then
        if s<194 then
          if s<174 then
            if s<164 then
              if s<159 then
                if s<157 then
                  11935+1*(s-155)
                else
                  11938+3*(s-157)
              else
                if s<161 then
                  11945+5*(s-159)
                else
                  if s<162 then
                    11956
                  else
                    11963+8*(s-162)
            else
              if s<169 then
                if s<166 then
                  11980+10*(s-164)
                else
                  if s<167 then
                    12001
                  else
                    12013+13*(s-167)
              else
                if s<171 then
                  12040+15*(s-169)
                else
                  if s<172 then
                    12071
                  else
                    12088+18*(s-172)
          else
            if s<184 then
              if s<179 then
                if s<176 then
                  12125+20*(s-174)
                else
                  if s<177 then
                    12166
                  else
                    12188+23*(s-177)
              else
                if s<181 then
                  12235+25*(s-179)
                else
                  if s<182 then
                    12286
                  else
                    12313+28*(s-182)
            else
              if s<189 then
                if s<186 then
                  12370+30*(s-184)
                else
                  if s<187 then
                    12431
                  else
                    12463+33*(s-187)
              else
                if s<191 then
                  12530+35*(s-189)
                else
                  if s<192 then
                    12601
                  else
                    12638+38*(s-192)
        else
          if s<213 then
            if s<203 then
              if s<198 then
                if s<196 then
                  12715+40*(s-194)
                else
                  12796+42*(s-196)
              else
                if s<200 then
                  12881+44*(s-198)
                else
                  if s<201 then
                    12970
                  else
                    13016+47*(s-201)
            else
              if s<208 then
                if s<205 then
                  13111+49*(s-203)
                else
                  if s<206 then
                    13210
                  else
                    13261+52*(s-206)
              else
                if s<210 then
                  13366+54*(s-208)
                else
                  if s<211 then
                    13475
                  else
                    13531+57*(s-211)
          else
            if s<223 then
              if s<218 then
                if s<215 then
                  13646+59*(s-213)
                else
                  if s<216 then
                    13765
                  else
                    13826+62*(s-216)
              else
                if s<220 then
                  13951+64*(s-218)
                else
                  if s<221 then
                    14080
                  else
                    14146+67*(s-221)
            else
              if s<228 then
                if s<225 then
                  14281+69*(s-223)
                else
                  if s<226 then
                    14420
                  else
                    14491+72*(s-226)
              else
                if s<230 then
                  14636+74*(s-228)
                else
                  if s<231 then
                    14785
                  else
                    14861+77*(s-231)
      else
        if s<272 then
          if s<252 then
            if s<242 then
              if s<237 then
                if s<235 then
                  15016+79*(s-233)
                else
                  15175+81*(s-235)
              else
                if s<239 then
                  15338+83*(s-237)
                else
                  if s<240 then
                    15505
                  else
                    15590+86*(s-240)
            else
              if s<247 then
                if s<244 then
                  15763+88*(s-242)
                else
                  if s<245 then
                    15940
                  else
                    16030+91*(s-245)
              else
                if s<249 then
                  16213+93*(s-247)
                else
                  if s<250 then
                    16400
                  else
                    16495+96*(s-250)
          else
            if s<262 then
              if s<257 then
                if s<254 then
                  16688+98*(s-252)
                else
                  if s<255 then
                    16885
                  else
                    16985+101*(s-255)
              else
                if s<259 then
                  17188+103*(s-257)
                else
                  if s<260 then
                    17395
                  else
                    17500+106*(s-260)
            else
              if s<267 then
                if s<264 then
                  17713+108*(s-262)
                else
                  if s<265 then
                    17930
                  else
                    18040+111*(s-265)
              else
                if s<269 then
                  18263+113*(s-267)
                else
                  if s<270 then
                    18490
                  else
                    18605+116*(s-270)
        else
          if s<291 then
            if s<281 then
              if s<276 then
                if s<274 then
                  18838+118*(s-272)
                else
                  19075+120*(s-274)
              else
                if s<278 then
                  19316+122*(s-276)
                else
                  if s<279 then
                    19561
                  else
                    19685+125*(s-279)
            else
              if s<286 then
                if s<283 then
                  19936+127*(s-281)
                else
                  if s<284 then
                    20191
                  else
                    20320+130*(s-284)
              else
                if s<288 then
                  20581+132*(s-286)
                else
                  if s<289 then
                    20846
                  else
                    20980+135*(s-289)
          else
            if s<301 then
              if s<296 then
                if s<293 then
                  21251+137*(s-291)
                else
                  if s<294 then
                    21526
                  else
                    21665+140*(s-294)
              else
                if s<298 then
                  21946+142*(s-296)
                else
                  if s<299 then
                    22231
                  else
                    22375+145*(s-299)
            else
              if s<306 then
                if s<303 then
                  22666+147*(s-301)
                else
                  if s<304 then
                    22961
                  else
                    23110+150*(s-304)
              else
                if s<308 then
                  23411+152*(s-306)
                else
                  if s<309 then
                    23716
                  else
                    23870+155*(s-309)
  else
    if s<466 then
      if s<388 then
        if s<349 then
          if s<330 then
            if s<320 then
              if s<315 then
                if s<313 then
                  24221+83*(s-311)
                else
                  24388+84*(s-313)
              else
                if s<317 then
                  24556+84*(s-315)
                else
                  24725+85*(s-317)
            else
              if s<325 then
                24980+86*(s-320)
              else
                if s<327 then
                  25411+87*(s-325)
                else
                  if s<328 then
                    25585
                  else
                    25672+88*(s-328)
          else
            if s<339 then
              if s<334 then
                if s<332 then
                  25848+88*(s-330)
                else
                  26024+89*(s-332)
              else
                if s<336 then
                  26202+89*(s-334)
                else
                  26380+90*(s-336)
            else
              if s<344 then
                if s<341 then
                  26650+90*(s-339)
                else
                  26831+91*(s-341)
              else
                27104+92*(s-344)
        else
          if s<368 then
            if s<358 then
              if s<353 then
                27565+93*(s-349)
              else
                if s<355 then
                  27938+94*(s-353)
                else
                  if s<356 then
                    28126
                  else
                    28220+95*(s-356)
            else
              if s<363 then
                if s<360 then
                  28410+95*(s-358)
                else
                  28600+96*(s-360)
              else
                if s<365 then
                  28888+96*(s-363)
                else
                  29081+97*(s-365)
          else
            if s<378 then
              if s<373 then
                29372+98*(s-368)
              else
                if s<375 then
                  29863+99*(s-373)
                else
                  if s<376 then
                    30061
                  else
                    30160+100*(s-376)
            else
              if s<383 then
                if s<380 then
                  30360+100*(s-378)
                else
                  30560+101*(s-380)
              else
                if s<385 then
                  30863+101*(s-383)
                else
                  31066+102*(s-385)
      else
        if s<427 then
          if s<407 then
            if s<397 then
              if s<392 then
                31372+103*(s-388)
              else
                31784+104*(s-392)
            else
              if s<402 then
                if s<399 then
                  32305+105*(s-397)
                else
                  if s<400 then
                    32515
                  else
                    32620+106*(s-400)
              else
                if s<404 then
                  32832+106*(s-402)
                else
                  33044+107*(s-404)
          else
            if s<417 then
              if s<412 then
                if s<409 then
                  33365+107*(s-407)
                else
                  33580+108*(s-409)
              else
                33904+109*(s-412)
            else
              if s<422 then
                if s<419 then
                  34450+110*(s-417)
                else
                  if s<420 then
                    34670
                  else
                    34780+111*(s-420)
              else
                if s<424 then
                  35002+111*(s-422)
                else
                  35224+112*(s-424)
        else
          if s<446 then
            if s<436 then
              if s<431 then
                if s<429 then
                  35560+112*(s-427)
                else
                  35785+113*(s-429)
              else
                if s<433 then
                  36011+113*(s-431)
                else
                  36238+114*(s-433)
            else
              if s<441 then
                36580+115*(s-436)
              else
                if s<443 then
                  37156+116*(s-441)
                else
                  if s<444 then
                    37388
                  else
                    37504+117*(s-444)
          else
            if s<456 then
              if s<451 then
                if s<448 then
                  37738+117*(s-446)
                else
                  37972+118*(s-448)
              else
                if s<453 then
                  38326+118*(s-451)
                else
                  38563+119*(s-453)
            else
              if s<461 then
                38920+120*(s-456)
              else
                if s<463 then
                  39521+121*(s-461)
                else
                  if s<464 then
                    39763
                  else
                    39884+122*(s-464)
    else
      if s<544 then
        if s<505 then
          if s<485 then
            if s<475 then
              if s<470 then
                if s<468 then
                  40128+122*(s-466)
                else
                  40372+123*(s-468)
              else
                if s<472 then
                  40618+123*(s-470)
                else
                  40864+124*(s-472)
            else
              if s<480 then
                if s<477 then
                  41236+124*(s-475)
                else
                  41485+125*(s-477)
              else
                41860+126*(s-480)
          else
            if s<495 then
              if s<490 then
                if s<487 then
                  42491+127*(s-485)
                else
                  if s<488 then
                    42745
                  else
                    42872+128*(s-488)
              else
                if s<492 then
                  43128+128*(s-490)
                else
                  43384+129*(s-492)
            else
              if s<500 then
                if s<497 then
                  43771+129*(s-495)
                else
                  44030+130*(s-497)
              else
                44420+131*(s-500)
        else
          if s<524 then
            if s<514 then
              if s<509 then
                45076+132*(s-505)
              else
                if s<511 then
                  45605+133*(s-509)
                else
                  if s<512 then
                    45871
                  else
                    46004+134*(s-512)
            else
              if s<519 then
                if s<516 then
                  46272+134*(s-514)
                else
                  46540+135*(s-516)
              else
                if s<521 then
                  46945+135*(s-519)
                else
                  47216+136*(s-521)
          else
            if s<534 then
              if s<529 then
                47624+137*(s-524)
              else
                if s<531 then
                  48310+138*(s-529)
                else
                  if s<532 then
                    48586
                  else
                    48724+139*(s-532)
            else
              if s<539 then
                if s<536 then
                  49002+139*(s-534)
                else
                  49280+140*(s-536)
              else
                if s<541 then
                  49700+140*(s-539)
                else
                  49981+141*(s-541)
      else
        if s<583 then
          if s<563 then
            if s<553 then
              if s<548 then
                50404+142*(s-544)
              else
                50972+143*(s-548)
            else
              if s<558 then
                if s<555 then
                  51688+144*(s-553)
                else
                  if s<556 then
                    51976
                  else
                    52120+145*(s-556)
              else
                if s<560 then
                  52410+145*(s-558)
                else
                  52700+146*(s-560)
          else
            if s<573 then
              if s<568 then
                if s<565 then
                  53138+146*(s-563)
                else
                  53431+147*(s-565)
              else
                53872+148*(s-568)
            else
              if s<578 then
                if s<575 then
                  54613+149*(s-573)
                else
                  if s<576 then
                    54923
                  else
                    55085+161*(s-576)
              else
                if s<580 then
                  55409+162*(s-578)
                else
                  if s<581 then
                    55734
                  else
                    55896+164*(s-581)
        else
          if s<602 then
            if s<592 then
              if s<587 then
                if s<585 then
                  56223+163*(s-583)
                else
                  56550+164*(s-585)
              else
                if s<589 then
                  56878+165*(s-587)
                else
                  if s<590 then
                    57208
                  else
                    57372+166*(s-590)
            else
              if s<597 then
                if s<594 then
                  57703+166*(s-592)
                else
                  if s<595 then
                    58034
                  else
                    58200+167*(s-595)
              else
                if s<599 then
                  58533+167*(s-597)
                else
                  if s<600 then
                    58867
                  else
                    59034+168*(s-600)
          else
            if s<612 then
              if s<607 then
                if s<604 then
                  59369+168*(s-602)
                else
                  if s<605 then
                    59705
                  else
                    59874+168*(s-605)
              else
                if s<609 then
                  60211+169*(s-607)
                else
                  if s<610 then
                    60550
                  else
                    60719+170*(s-610)
            else
              if s<617 then
                if s<614 then
                  61059+170*(s-612)
                else
                  61399+171*(s-614)
              else
                if s<619 then
                  61912+171*(s-617)
                else
                  62255+172*(s-619)

private theorem slice_0 :
    FiniteBooleanRows.slice 622 32 (row 78 values) 0=true := by decide +kernel

private theorem slice_1 :
    FiniteBooleanRows.slice 622 32 (row 78 values) 1=true := by decide +kernel

private theorem slice_2 :
    FiniteBooleanRows.slice 622 32 (row 78 values) 2=true := by decide +kernel

private theorem slice_3 :
    FiniteBooleanRows.slice 622 32 (row 78 values) 3=true := by decide +kernel

private theorem slice_4 :
    FiniteBooleanRows.slice 622 32 (row 78 values) 4=true := by decide +kernel

private theorem slice_5 :
    FiniteBooleanRows.slice 622 32 (row 78 values) 5=true := by decide +kernel

private theorem slice_6 :
    FiniteBooleanRows.slice 622 32 (row 78 values) 6=true := by decide +kernel

private theorem slice_7 :
    FiniteBooleanRows.slice 622 32 (row 78 values) 7=true := by decide +kernel

private theorem slice_8 :
    FiniteBooleanRows.slice 622 32 (row 78 values) 8=true := by decide +kernel

private theorem slice_9 :
    FiniteBooleanRows.slice 622 32 (row 78 values) 9=true := by decide +kernel

private theorem slice_10 :
    FiniteBooleanRows.slice 622 32 (row 78 values) 10=true := by decide +kernel

private theorem slice_11 :
    FiniteBooleanRows.slice 622 32 (row 78 values) 11=true := by decide +kernel

private theorem slice_12 :
    FiniteBooleanRows.slice 622 32 (row 78 values) 12=true := by decide +kernel

private theorem slice_13 :
    FiniteBooleanRows.slice 622 32 (row 78 values) 13=true := by decide +kernel

private theorem slice_14 :
    FiniteBooleanRows.slice 622 32 (row 78 values) 14=true := by decide +kernel

private theorem slice_15 :
    FiniteBooleanRows.slice 622 32 (row 78 values) 15=true := by decide +kernel

private theorem slice_16 :
    FiniteBooleanRows.slice 622 32 (row 78 values) 16=true := by decide +kernel

private theorem slice_17 :
    FiniteBooleanRows.slice 622 32 (row 78 values) 17=true := by decide +kernel

private theorem slice_18 :
    FiniteBooleanRows.slice 622 32 (row 78 values) 18=true := by decide +kernel

private theorem slice_19 :
    FiniteBooleanRows.slice 622 32 (row 78 values) 19=true := by decide +kernel

private theorem rows : (List.range (order 78+1)).all (row 78 values)=true := by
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

theorem profile : Nonempty (Profile 78) :=
  profile_from_rows 78 values rows (by decide +kernel)

#print axioms profile

end Erdos556External.Even47ProfileData78
