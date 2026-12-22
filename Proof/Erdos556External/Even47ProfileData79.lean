module
import all Erdos556External.Even47ProfileWitness
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini. Private profile certificate for the half-length 79. -/
namespace Erdos556External.Even47ProfileData79

open Erdos556External.Even47Numerics
open Erdos556External.Even47ProfileWitness
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def values (s : Nat) : Nat :=
  if s<315 then
    if s<157 then
      if s<78 then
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
          if s<58 then
            if s<48 then
              if s<43 then
                if s<41 then
                  741+39*(s-39)
                else
                  820+41*(s-41)
              else
                if s<45 then
                  903+43*(s-43)
                else
                  if s<46 then
                    990
                  else
                    1035+46*(s-46)
            else
              if s<53 then
                if s<50 then
                  1128+48*(s-48)
                else
                  if s<51 then
                    1225
                  else
                    1275+51*(s-51)
              else
                if s<55 then
                  1378+53*(s-53)
                else
                  if s<56 then
                    1485
                  else
                    1540+56*(s-56)
          else
            if s<68 then
              if s<63 then
                if s<60 then
                  1653+58*(s-58)
                else
                  if s<61 then
                    1770
                  else
                    1830+61*(s-61)
              else
                if s<65 then
                  1953+63*(s-63)
                else
                  if s<66 then
                    2080
                  else
                    2145+66*(s-66)
            else
              if s<73 then
                if s<70 then
                  2278+68*(s-68)
                else
                  if s<71 then
                    2415
                  else
                    2485+71*(s-71)
              else
                if s<75 then
                  2628+73*(s-73)
                else
                  if s<76 then
                    2775
                  else
                    2850+76*(s-76)
      else
        if s<117 then
          if s<97 then
            if s<87 then
              if s<82 then
                if s<80 then
                  3003+78*(s-78)
                else
                  3160+80*(s-80)
              else
                if s<84 then
                  3321+82*(s-82)
                else
                  if s<85 then
                    3486
                  else
                    3570+85*(s-85)
            else
              if s<92 then
                if s<89 then
                  3741+87*(s-87)
                else
                  if s<90 then
                    3916
                  else
                    4005+90*(s-90)
              else
                if s<94 then
                  4186+92*(s-92)
                else
                  if s<95 then
                    4371
                  else
                    4465+95*(s-95)
          else
            if s<107 then
              if s<102 then
                if s<99 then
                  4656+97*(s-97)
                else
                  if s<100 then
                    4851
                  else
                    4950+100*(s-100)
              else
                if s<104 then
                  5151+102*(s-102)
                else
                  if s<105 then
                    5356
                  else
                    5460+105*(s-105)
            else
              if s<112 then
                if s<109 then
                  5671+107*(s-107)
                else
                  if s<110 then
                    5886
                  else
                    5995+110*(s-110)
              else
                if s<114 then
                  6216+112*(s-112)
                else
                  if s<115 then
                    6441
                  else
                    6555+115*(s-115)
        else
          if s<137 then
            if s<127 then
              if s<122 then
                if s<119 then
                  6786+117*(s-117)
                else
                  if s<120 then
                    7021
                  else
                    7140+120*(s-120)
              else
                if s<124 then
                  7381+122*(s-122)
                else
                  if s<125 then
                    7626
                  else
                    7750+125*(s-125)
            else
              if s<132 then
                if s<129 then
                  8001+127*(s-127)
                else
                  if s<130 then
                    8256
                  else
                    8385+130*(s-130)
              else
                if s<134 then
                  8646+132*(s-132)
                else
                  if s<135 then
                    8911
                  else
                    9045+135*(s-135)
          else
            if s<147 then
              if s<142 then
                if s<139 then
                  9316+137*(s-137)
                else
                  if s<140 then
                    9591
                  else
                    9730+140*(s-140)
              else
                if s<144 then
                  10011+142*(s-142)
                else
                  if s<145 then
                    10296
                  else
                    10440+145*(s-145)
            else
              if s<152 then
                if s<149 then
                  10731+147*(s-147)
                else
                  if s<150 then
                    11026
                  else
                    11175+150*(s-150)
              else
                if s<154 then
                  11476+152*(s-152)
                else
                  if s<155 then
                    11781
                  else
                    11935+155*(s-155)
    else
      if s<236 then
        if s<196 then
          if s<176 then
            if s<166 then
              if s<161 then
                if s<159 then
                  12246+1*(s-157)
                else
                  12249+3*(s-159)
              else
                if s<163 then
                  12256+5*(s-161)
                else
                  if s<164 then
                    12267
                  else
                    12274+8*(s-164)
            else
              if s<171 then
                if s<168 then
                  12291+10*(s-166)
                else
                  if s<169 then
                    12312
                  else
                    12324+13*(s-169)
              else
                if s<173 then
                  12351+15*(s-171)
                else
                  if s<174 then
                    12382
                  else
                    12399+18*(s-174)
          else
            if s<186 then
              if s<181 then
                if s<178 then
                  12436+20*(s-176)
                else
                  if s<179 then
                    12477
                  else
                    12499+23*(s-179)
              else
                if s<183 then
                  12546+25*(s-181)
                else
                  if s<184 then
                    12597
                  else
                    12624+28*(s-184)
            else
              if s<191 then
                if s<188 then
                  12681+30*(s-186)
                else
                  if s<189 then
                    12742
                  else
                    12774+33*(s-189)
              else
                if s<193 then
                  12841+35*(s-191)
                else
                  if s<194 then
                    12912
                  else
                    12949+38*(s-194)
        else
          if s<216 then
            if s<206 then
              if s<201 then
                if s<198 then
                  13026+40*(s-196)
                else
                  if s<199 then
                    13107
                  else
                    13149+43*(s-199)
              else
                if s<203 then
                  13236+45*(s-201)
                else
                  if s<204 then
                    13327
                  else
                    13374+48*(s-204)
            else
              if s<211 then
                if s<208 then
                  13471+50*(s-206)
                else
                  if s<209 then
                    13572
                  else
                    13624+53*(s-209)
              else
                if s<213 then
                  13731+55*(s-211)
                else
                  if s<214 then
                    13842
                  else
                    13899+58*(s-214)
          else
            if s<226 then
              if s<221 then
                if s<218 then
                  14016+60*(s-216)
                else
                  if s<219 then
                    14137
                  else
                    14199+63*(s-219)
              else
                if s<223 then
                  14326+65*(s-221)
                else
                  if s<224 then
                    14457
                  else
                    14524+68*(s-224)
            else
              if s<231 then
                if s<228 then
                  14661+70*(s-226)
                else
                  if s<229 then
                    14802
                  else
                    14874+73*(s-229)
              else
                if s<233 then
                  15021+75*(s-231)
                else
                  if s<234 then
                    15172
                  else
                    15249+78*(s-234)
      else
        if s<275 then
          if s<255 then
            if s<245 then
              if s<240 then
                if s<238 then
                  15406+80*(s-236)
                else
                  15567+82*(s-238)
              else
                if s<242 then
                  15732+84*(s-240)
                else
                  if s<243 then
                    15901
                  else
                    15987+87*(s-243)
            else
              if s<250 then
                if s<247 then
                  16162+89*(s-245)
                else
                  if s<248 then
                    16341
                  else
                    16432+92*(s-248)
              else
                if s<252 then
                  16617+94*(s-250)
                else
                  if s<253 then
                    16806
                  else
                    16902+97*(s-253)
          else
            if s<265 then
              if s<260 then
                if s<257 then
                  17097+99*(s-255)
                else
                  if s<258 then
                    17296
                  else
                    17397+102*(s-258)
              else
                if s<262 then
                  17602+104*(s-260)
                else
                  if s<263 then
                    17811
                  else
                    17917+107*(s-263)
            else
              if s<270 then
                if s<267 then
                  18132+109*(s-265)
                else
                  if s<268 then
                    18351
                  else
                    18462+112*(s-268)
              else
                if s<272 then
                  18687+114*(s-270)
                else
                  if s<273 then
                    18916
                  else
                    19032+117*(s-273)
        else
          if s<295 then
            if s<285 then
              if s<280 then
                if s<277 then
                  19267+119*(s-275)
                else
                  if s<278 then
                    19506
                  else
                    19627+122*(s-278)
              else
                if s<282 then
                  19872+124*(s-280)
                else
                  if s<283 then
                    20121
                  else
                    20247+127*(s-283)
            else
              if s<290 then
                if s<287 then
                  20502+129*(s-285)
                else
                  if s<288 then
                    20761
                  else
                    20892+132*(s-288)
              else
                if s<292 then
                  21157+134*(s-290)
                else
                  if s<293 then
                    21426
                  else
                    21562+137*(s-293)
          else
            if s<305 then
              if s<300 then
                if s<297 then
                  21837+139*(s-295)
                else
                  if s<298 then
                    22116
                  else
                    22257+142*(s-298)
              else
                if s<302 then
                  22542+144*(s-300)
                else
                  if s<303 then
                    22831
                  else
                    22977+147*(s-303)
            else
              if s<310 then
                if s<307 then
                  23272+149*(s-305)
                else
                  if s<308 then
                    23571
                  else
                    23722+152*(s-308)
              else
                if s<312 then
                  24027+154*(s-310)
                else
                  if s<313 then
                    24336
                  else
                    24492+157*(s-313)
  else
    if s<472 then
      if s<393 then
        if s<354 then
          if s<334 then
            if s<324 then
              if s<319 then
                if s<317 then
                  24843+84*(s-315)
                else
                  25012+85*(s-317)
              else
                if s<321 then
                  25182+85*(s-319)
                else
                  25353+86*(s-321)
            else
              if s<329 then
                25611+87*(s-324)
              else
                if s<331 then
                  26047+88*(s-329)
                else
                  if s<332 then
                    26223
                  else
                    26311+89*(s-332)
          else
            if s<344 then
              if s<339 then
                if s<336 then
                  26489+89*(s-334)
                else
                  26667+90*(s-336)
              else
                if s<341 then
                  26937+90*(s-339)
                else
                  27118+91*(s-341)
            else
              if s<349 then
                27391+92*(s-344)
              else
                if s<351 then
                  27852+93*(s-349)
                else
                  if s<352 then
                    28038
                  else
                    28131+94*(s-352)
        else
          if s<373 then
            if s<363 then
              if s<358 then
                if s<356 then
                  28319+94*(s-354)
                else
                  28507+95*(s-356)
              else
                if s<360 then
                  28697+95*(s-358)
                else
                  28887+96*(s-360)
            else
              if s<368 then
                if s<365 then
                  29175+96*(s-363)
                else
                  29368+97*(s-365)
              else
                29659+98*(s-368)
          else
            if s<383 then
              if s<378 then
                if s<375 then
                  30150+99*(s-373)
                else
                  if s<376 then
                    30348
                  else
                    30447+100*(s-376)
              else
                if s<380 then
                  30647+100*(s-378)
                else
                  30847+101*(s-380)
            else
              if s<388 then
                if s<385 then
                  31150+101*(s-383)
                else
                  31353+102*(s-385)
              else
                31659+103*(s-388)
      else
        if s<432 then
          if s<412 then
            if s<402 then
              if s<397 then
                32175+104*(s-393)
              else
                if s<399 then
                  32592+105*(s-397)
                else
                  if s<400 then
                    32802
                  else
                    32907+106*(s-400)
            else
              if s<407 then
                if s<404 then
                  33119+106*(s-402)
                else
                  33331+107*(s-404)
              else
                if s<409 then
                  33652+107*(s-407)
                else
                  33867+108*(s-409)
          else
            if s<422 then
              if s<417 then
                34191+109*(s-412)
              else
                if s<419 then
                  34737+110*(s-417)
                else
                  if s<420 then
                    34957
                  else
                    35067+111*(s-420)
            else
              if s<427 then
                if s<424 then
                  35289+111*(s-422)
                else
                  35511+112*(s-424)
              else
                if s<429 then
                  35847+112*(s-427)
                else
                  36072+113*(s-429)
        else
          if s<452 then
            if s<442 then
              if s<437 then
                36411+114*(s-432)
              else
                if s<439 then
                  36982+115*(s-437)
                else
                  if s<440 then
                    37212
                  else
                    37327+116*(s-440)
            else
              if s<447 then
                if s<444 then
                  37559+116*(s-442)
                else
                  37791+117*(s-444)
              else
                if s<449 then
                  38142+117*(s-447)
                else
                  38377+118*(s-449)
          else
            if s<462 then
              if s<457 then
                38731+119*(s-452)
              else
                if s<459 then
                  39327+120*(s-457)
                else
                  if s<460 then
                    39567
                  else
                    39687+121*(s-460)
            else
              if s<467 then
                if s<464 then
                  39929+121*(s-462)
                else
                  40171+122*(s-464)
              else
                if s<469 then
                  40537+122*(s-467)
                else
                  40782+123*(s-469)
    else
      if s<551 then
        if s<511 then
          if s<491 then
            if s<481 then
              if s<476 then
                41151+124*(s-472)
              else
                41647+125*(s-476)
            else
              if s<486 then
                if s<483 then
                  42273+126*(s-481)
                else
                  if s<484 then
                    42525
                  else
                    42651+127*(s-484)
              else
                if s<488 then
                  42905+127*(s-486)
                else
                  43159+128*(s-488)
          else
            if s<501 then
              if s<496 then
                if s<493 then
                  43543+128*(s-491)
                else
                  43800+129*(s-493)
              else
                44187+130*(s-496)
            else
              if s<506 then
                if s<503 then
                  44838+131*(s-501)
                else
                  if s<504 then
                    45100
                  else
                    45231+132*(s-504)
              else
                if s<508 then
                  45495+132*(s-506)
                else
                  45759+133*(s-508)
        else
          if s<531 then
            if s<521 then
              if s<516 then
                if s<513 then
                  46158+133*(s-511)
                else
                  46425+134*(s-513)
              else
                46827+135*(s-516)
            else
              if s<526 then
                if s<523 then
                  47503+136*(s-521)
                else
                  if s<524 then
                    47775
                  else
                    47911+137*(s-524)
              else
                if s<528 then
                  48185+137*(s-526)
                else
                  48459+138*(s-528)
          else
            if s<541 then
              if s<536 then
                if s<533 then
                  48873+138*(s-531)
                else
                  49150+139*(s-533)
              else
                49567+140*(s-536)
            else
              if s<546 then
                if s<543 then
                  50268+141*(s-541)
                else
                  if s<544 then
                    50550
                  else
                    50691+142*(s-544)
              else
                if s<548 then
                  50975+142*(s-546)
                else
                  51259+143*(s-548)
      else
        if s<590 then
          if s<570 then
            if s<560 then
              if s<555 then
                if s<553 then
                  51688+143*(s-551)
                else
                  51975+144*(s-553)
              else
                if s<557 then
                  52263+144*(s-555)
                else
                  52552+145*(s-557)
            else
              if s<565 then
                52987+146*(s-560)
              else
                if s<567 then
                  53718+147*(s-565)
                else
                  if s<568 then
                    54012
                  else
                    54159+148*(s-568)
          else
            if s<580 then
              if s<575 then
                if s<572 then
                  54455+148*(s-570)
                else
                  54751+149*(s-572)
              else
                if s<577 then
                  55198+149*(s-575)
                else
                  55497+150*(s-577)
            else
              if s<585 then
                if s<582 then
                  55955+163*(s-580)
                else
                  56281+164*(s-582)
              else
                if s<587 then
                  56773+164*(s-585)
                else
                  57102+165*(s-587)
        else
          if s<610 then
            if s<600 then
              if s<595 then
                57597+166*(s-590)
              else
                58427+167*(s-595)
            else
              if s<605 then
                59263+168*(s-600)
              else
                if s<607 then
                  60104+169*(s-605)
                else
                  if s<608 then
                    60442
                  else
                    60612+169*(s-608)
          else
            if s<620 then
              if s<615 then
                if s<612 then
                  60951+170*(s-610)
                else
                  if s<613 then
                    61292
                  else
                    61462+171*(s-613)
              else
                if s<617 then
                  61804+172*(s-615)
                else
                  62147+172*(s-617)
            else
              if s<625 then
                if s<622 then
                  62663+172*(s-620)
                else
                  63008+173*(s-622)
              else
                63527+174*(s-625)

private theorem slice_0 :
    FiniteBooleanRows.slice 630 32 (row 79 values) 0=true := by decide +kernel

private theorem slice_1 :
    FiniteBooleanRows.slice 630 32 (row 79 values) 1=true := by decide +kernel

private theorem slice_2 :
    FiniteBooleanRows.slice 630 32 (row 79 values) 2=true := by decide +kernel

private theorem slice_3 :
    FiniteBooleanRows.slice 630 32 (row 79 values) 3=true := by decide +kernel

private theorem slice_4 :
    FiniteBooleanRows.slice 630 32 (row 79 values) 4=true := by decide +kernel

private theorem slice_5 :
    FiniteBooleanRows.slice 630 32 (row 79 values) 5=true := by decide +kernel

private theorem slice_6 :
    FiniteBooleanRows.slice 630 32 (row 79 values) 6=true := by decide +kernel

private theorem slice_7 :
    FiniteBooleanRows.slice 630 32 (row 79 values) 7=true := by decide +kernel

private theorem slice_8 :
    FiniteBooleanRows.slice 630 32 (row 79 values) 8=true := by decide +kernel

private theorem slice_9 :
    FiniteBooleanRows.slice 630 32 (row 79 values) 9=true := by decide +kernel

private theorem slice_10 :
    FiniteBooleanRows.slice 630 32 (row 79 values) 10=true := by decide +kernel

private theorem slice_11 :
    FiniteBooleanRows.slice 630 32 (row 79 values) 11=true := by decide +kernel

private theorem slice_12 :
    FiniteBooleanRows.slice 630 32 (row 79 values) 12=true := by decide +kernel

private theorem slice_13 :
    FiniteBooleanRows.slice 630 32 (row 79 values) 13=true := by decide +kernel

private theorem slice_14 :
    FiniteBooleanRows.slice 630 32 (row 79 values) 14=true := by decide +kernel

private theorem slice_15 :
    FiniteBooleanRows.slice 630 32 (row 79 values) 15=true := by decide +kernel

private theorem slice_16 :
    FiniteBooleanRows.slice 630 32 (row 79 values) 16=true := by decide +kernel

private theorem slice_17 :
    FiniteBooleanRows.slice 630 32 (row 79 values) 17=true := by decide +kernel

private theorem slice_18 :
    FiniteBooleanRows.slice 630 32 (row 79 values) 18=true := by decide +kernel

private theorem slice_19 :
    FiniteBooleanRows.slice 630 32 (row 79 values) 19=true := by decide +kernel

private theorem rows : (List.range (order 79+1)).all (row 79 values)=true := by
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

theorem profile : Nonempty (Profile 79) :=
  profile_from_rows 79 values rows (by decide +kernel)

#print axioms profile

end Erdos556External.Even47ProfileData79
