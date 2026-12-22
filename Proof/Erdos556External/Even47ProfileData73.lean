module
import all Erdos556External.Even47ProfileWitness
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini. Private profile certificate for the half-length 73. -/
namespace Erdos556External.Even47ProfileData73

open Erdos556External.Even47Numerics
open Erdos556External.Even47ProfileWitness
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def values (s : Nat) : Nat :=
  if s<291 then
    if s<145 then
      if s<72 then
        if s<36 then
          if s<18 then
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
              if s<13 then
                if s<11 then
                  36+9*(s-9)
                else
                  55+11*(s-11)
              else
                if s<15 then
                  78+13*(s-13)
                else
                  if s<16 then
                    105
                  else
                    120+16*(s-16)
          else
            if s<27 then
              if s<22 then
                if s<20 then
                  153+18*(s-18)
                else
                  190+20*(s-20)
              else
                if s<24 then
                  231+22*(s-22)
                else
                  if s<25 then
                    276
                  else
                    300+25*(s-25)
            else
              if s<31 then
                if s<29 then
                  351+27*(s-27)
                else
                  406+29*(s-29)
              else
                if s<33 then
                  465+31*(s-31)
                else
                  if s<34 then
                    528
                  else
                    561+34*(s-34)
        else
          if s<54 then
            if s<45 then
              if s<40 then
                if s<38 then
                  630+36*(s-36)
                else
                  703+38*(s-38)
              else
                if s<42 then
                  780+40*(s-40)
                else
                  if s<43 then
                    861
                  else
                    903+43*(s-43)
            else
              if s<49 then
                if s<47 then
                  990+45*(s-45)
                else
                  1081+47*(s-47)
              else
                if s<51 then
                  1176+49*(s-49)
                else
                  if s<52 then
                    1275
                  else
                    1326+52*(s-52)
          else
            if s<63 then
              if s<58 then
                if s<56 then
                  1431+54*(s-54)
                else
                  1540+56*(s-56)
              else
                if s<60 then
                  1653+58*(s-58)
                else
                  if s<61 then
                    1770
                  else
                    1830+61*(s-61)
            else
              if s<67 then
                if s<65 then
                  1953+63*(s-63)
                else
                  2080+65*(s-65)
              else
                if s<69 then
                  2211+67*(s-67)
                else
                  if s<70 then
                    2346
                  else
                    2415+70*(s-70)
      else
        if s<108 then
          if s<90 then
            if s<81 then
              if s<76 then
                if s<74 then
                  2556+72*(s-72)
                else
                  2701+74*(s-74)
              else
                if s<78 then
                  2850+76*(s-76)
                else
                  if s<79 then
                    3003
                  else
                    3081+79*(s-79)
            else
              if s<85 then
                if s<83 then
                  3240+81*(s-81)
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
            if s<99 then
              if s<94 then
                if s<92 then
                  4005+90*(s-90)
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
              if s<103 then
                if s<101 then
                  4851+99*(s-99)
                else
                  5050+101*(s-101)
              else
                if s<105 then
                  5253+103*(s-103)
                else
                  if s<106 then
                    5460
                  else
                    5565+106*(s-106)
        else
          if s<126 then
            if s<117 then
              if s<112 then
                if s<110 then
                  5778+108*(s-108)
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
              if s<121 then
                if s<119 then
                  6786+117*(s-117)
                else
                  7021+119*(s-119)
              else
                if s<123 then
                  7260+121*(s-121)
                else
                  if s<124 then
                    7503
                  else
                    7626+124*(s-124)
          else
            if s<135 then
              if s<130 then
                if s<128 then
                  7875+126*(s-126)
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
      if s<218 then
        if s<181 then
          if s<163 then
            if s<154 then
              if s<149 then
                if s<147 then
                  10440+1*(s-145)
                else
                  10443+3*(s-147)
              else
                if s<151 then
                  10450+5*(s-149)
                else
                  if s<152 then
                    10461
                  else
                    10468+8*(s-152)
            else
              if s<158 then
                if s<156 then
                  10485+10*(s-154)
                else
                  10506+12*(s-156)
              else
                if s<160 then
                  10531+14*(s-158)
                else
                  if s<161 then
                    10560
                  else
                    10576+17*(s-161)
          else
            if s<172 then
              if s<167 then
                if s<165 then
                  10611+19*(s-163)
                else
                  10650+21*(s-165)
              else
                if s<169 then
                  10693+23*(s-167)
                else
                  if s<170 then
                    10740
                  else
                    10765+26*(s-170)
            else
              if s<176 then
                if s<174 then
                  10818+28*(s-172)
                else
                  10875+30*(s-174)
              else
                if s<178 then
                  10936+32*(s-176)
                else
                  if s<179 then
                    11001
                  else
                    11035+35*(s-179)
        else
          if s<199 then
            if s<190 then
              if s<185 then
                if s<183 then
                  11106+37*(s-181)
                else
                  11181+39*(s-183)
              else
                if s<187 then
                  11260+41*(s-185)
                else
                  if s<188 then
                    11343
                  else
                    11386+44*(s-188)
            else
              if s<194 then
                if s<192 then
                  11475+46*(s-190)
                else
                  11568+48*(s-192)
              else
                if s<196 then
                  11665+50*(s-194)
                else
                  if s<197 then
                    11766
                  else
                    11818+53*(s-197)
          else
            if s<208 then
              if s<203 then
                if s<201 then
                  11925+55*(s-199)
                else
                  12036+57*(s-201)
              else
                if s<205 then
                  12151+59*(s-203)
                else
                  if s<206 then
                    12270
                  else
                    12331+62*(s-206)
            else
              if s<213 then
                if s<210 then
                  12456+64*(s-208)
                else
                  if s<211 then
                    12585
                  else
                    12651+67*(s-211)
              else
                if s<215 then
                  12786+69*(s-213)
                else
                  if s<216 then
                    12925
                  else
                    12996+72*(s-216)
      else
        if s<254 then
          if s<236 then
            if s<227 then
              if s<222 then
                if s<220 then
                  13141+74*(s-218)
                else
                  13290+76*(s-220)
              else
                if s<224 then
                  13443+78*(s-222)
                else
                  if s<225 then
                    13600
                  else
                    13680+81*(s-225)
            else
              if s<231 then
                if s<229 then
                  13843+83*(s-227)
                else
                  14010+85*(s-229)
              else
                if s<233 then
                  14181+87*(s-231)
                else
                  if s<234 then
                    14356
                  else
                    14445+90*(s-234)
          else
            if s<245 then
              if s<240 then
                if s<238 then
                  14626+92*(s-236)
                else
                  14811+94*(s-238)
              else
                if s<242 then
                  15000+96*(s-240)
                else
                  if s<243 then
                    15193
                  else
                    15291+99*(s-243)
            else
              if s<249 then
                if s<247 then
                  15490+101*(s-245)
                else
                  15693+103*(s-247)
              else
                if s<251 then
                  15900+105*(s-249)
                else
                  if s<252 then
                    16111
                  else
                    16218+108*(s-252)
        else
          if s<272 then
            if s<263 then
              if s<258 then
                if s<256 then
                  16435+110*(s-254)
                else
                  16656+112*(s-256)
              else
                if s<260 then
                  16881+114*(s-258)
                else
                  if s<261 then
                    17110
                  else
                    17226+117*(s-261)
            else
              if s<267 then
                if s<265 then
                  17461+119*(s-263)
                else
                  17700+121*(s-265)
              else
                if s<269 then
                  17943+123*(s-267)
                else
                  if s<270 then
                    18190
                  else
                    18315+126*(s-270)
          else
            if s<281 then
              if s<276 then
                if s<274 then
                  18568+128*(s-272)
                else
                  18825+130*(s-274)
              else
                if s<278 then
                  19086+132*(s-276)
                else
                  if s<279 then
                    19351
                  else
                    19485+135*(s-279)
            else
              if s<286 then
                if s<283 then
                  19756+137*(s-281)
                else
                  if s<284 then
                    20031
                  else
                    20170+140*(s-284)
              else
                if s<288 then
                  20451+142*(s-286)
                else
                  if s<289 then
                    20736
                  else
                    20880+145*(s-289)
  else
    if s<436 then
      if s<363 then
        if s<327 then
          if s<309 then
            if s<300 then
              if s<295 then
                if s<293 then
                  21231+78*(s-291)
                else
                  21388+79*(s-293)
              else
                if s<297 then
                  21546+79*(s-295)
                else
                  21705+80*(s-297)
            else
              if s<304 then
                21945+81*(s-300)
              else
                22269+82*(s-304)
          else
            if s<318 then
              if s<313 then
                22680+83*(s-309)
              else
                if s<315 then
                  23013+84*(s-313)
                else
                  if s<316 then
                    23181
                  else
                    23265+85*(s-316)
            else
              if s<322 then
                if s<320 then
                  23435+85*(s-318)
                else
                  23605+86*(s-320)
              else
                if s<324 then
                  23777+86*(s-322)
                else
                  23949+87*(s-324)
        else
          if s<345 then
            if s<336 then
              if s<331 then
                if s<329 then
                  24210+87*(s-327)
                else
                  24385+88*(s-329)
              else
                if s<333 then
                  24561+88*(s-331)
                else
                  24738+89*(s-333)
            else
              if s<340 then
                25005+90*(s-336)
              else
                25365+91*(s-340)
          else
            if s<354 then
              if s<349 then
                25821+92*(s-345)
              else
                if s<351 then
                  26190+93*(s-349)
                else
                  if s<352 then
                    26376
                  else
                    26469+94*(s-352)
            else
              if s<358 then
                if s<356 then
                  26657+94*(s-354)
                else
                  26845+95*(s-356)
              else
                if s<360 then
                  27035+95*(s-358)
                else
                  27225+96*(s-360)
      else
        if s<399 then
          if s<381 then
            if s<372 then
              if s<367 then
                if s<365 then
                  27513+96*(s-363)
                else
                  27706+97*(s-365)
              else
                if s<369 then
                  27900+97*(s-367)
                else
                  28095+98*(s-369)
            else
              if s<376 then
                28389+99*(s-372)
              else
                28785+100*(s-376)
          else
            if s<390 then
              if s<385 then
                29286+101*(s-381)
              else
                if s<387 then
                  29691+102*(s-385)
                else
                  if s<388 then
                    29895
                  else
                    29997+103*(s-388)
            else
              if s<394 then
                if s<392 then
                  30203+103*(s-390)
                else
                  30409+104*(s-392)
              else
                if s<396 then
                  30617+104*(s-394)
                else
                  30825+105*(s-396)
        else
          if s<417 then
            if s<408 then
              if s<403 then
                if s<401 then
                  31140+105*(s-399)
                else
                  31351+106*(s-401)
              else
                if s<405 then
                  31563+106*(s-403)
                else
                  31776+107*(s-405)
            else
              if s<412 then
                32097+108*(s-408)
              else
                32529+109*(s-412)
          else
            if s<426 then
              if s<421 then
                33075+110*(s-417)
              else
                if s<423 then
                  33516+111*(s-421)
                else
                  if s<424 then
                    33738
                  else
                    33849+112*(s-424)
            else
              if s<431 then
                if s<428 then
                  34073+112*(s-426)
                else
                  34297+113*(s-428)
              else
                if s<433 then
                  34636+113*(s-431)
                else
                  34863+114*(s-433)
    else
      if s<509 then
        if s<472 then
          if s<454 then
            if s<445 then
              if s<440 then
                35205+115*(s-436)
              else
                35665+116*(s-440)
            else
              if s<449 then
                36246+117*(s-445)
              else
                if s<451 then
                  36715+118*(s-449)
                else
                  if s<452 then
                    36951
                  else
                    37069+119*(s-452)
          else
            if s<463 then
              if s<458 then
                if s<456 then
                  37307+119*(s-454)
                else
                  37545+120*(s-456)
              else
                if s<460 then
                  37785+120*(s-458)
                else
                  38025+121*(s-460)
            else
              if s<467 then
                if s<465 then
                  38388+121*(s-463)
                else
                  38631+122*(s-465)
              else
                if s<469 then
                  38875+122*(s-467)
                else
                  39120+123*(s-469)
        else
          if s<490 then
            if s<481 then
              if s<476 then
                39489+124*(s-472)
              else
                39985+125*(s-476)
            else
              if s<485 then
                40611+126*(s-481)
              else
                if s<487 then
                  41116+127*(s-485)
                else
                  if s<488 then
                    41370
                  else
                    41497+128*(s-488)
          else
            if s<499 then
              if s<494 then
                if s<492 then
                  41753+128*(s-490)
                else
                  42009+129*(s-492)
              else
                if s<496 then
                  42267+129*(s-494)
                else
                  42525+130*(s-496)
            else
              if s<504 then
                if s<501 then
                  42915+130*(s-499)
                else
                  43176+131*(s-501)
              else
                43569+132*(s-504)
      else
        if s<545 then
          if s<527 then
            if s<518 then
              if s<513 then
                44230+133*(s-509)
              else
                if s<515 then
                  44763+134*(s-513)
                else
                  if s<516 then
                    45031
                  else
                    45165+135*(s-516)
            else
              if s<522 then
                if s<520 then
                  45435+135*(s-518)
                else
                  45705+136*(s-520)
              else
                if s<524 then
                  45977+136*(s-522)
                else
                  46249+137*(s-524)
          else
            if s<536 then
              if s<531 then
                if s<529 then
                  46660+137*(s-527)
                else
                  46935+138*(s-529)
              else
                if s<533 then
                  47211+138*(s-531)
                else
                  47488+139*(s-533)
            else
              if s<540 then
                47905+140*(s-536)
              else
                48465+141*(s-540)
        else
          if s<563 then
            if s<554 then
              if s<549 then
                if s<547 then
                  49171+142*(s-545)
                else
                  49455+145*(s-547)
              else
                if s<551 then
                  49753+154*(s-549)
                else
                  if s<552 then
                    50061
                  else
                    50216+154*(s-552)
            else
              if s<558 then
                if s<556 then
                  50525+155*(s-554)
                else
                  50835+156*(s-556)
              else
                if s<560 then
                  51146+156*(s-558)
                else
                  if s<561 then
                    51458
                  else
                    51615+156*(s-561)
          else
            if s<572 then
              if s<567 then
                if s<565 then
                  51928+157*(s-563)
                else
                  52243+157*(s-565)
              else
                if s<569 then
                  52558+158*(s-567)
                else
                  if s<570 then
                    52874
                  else
                    53032+159*(s-570)
            else
              if s<577 then
                if s<574 then
                  53350+159*(s-572)
                else
                  53668+160*(s-574)
              else
                if s<579 then
                  54148+160*(s-577)
                else
                  if s<580 then
                    54469
                  else
                    54629+161*(s-580)

private theorem slice_0 :
    FiniteBooleanRows.slice 582 32 (row 73 values) 0=true := by decide +kernel

private theorem slice_1 :
    FiniteBooleanRows.slice 582 32 (row 73 values) 1=true := by decide +kernel

private theorem slice_2 :
    FiniteBooleanRows.slice 582 32 (row 73 values) 2=true := by decide +kernel

private theorem slice_3 :
    FiniteBooleanRows.slice 582 32 (row 73 values) 3=true := by decide +kernel

private theorem slice_4 :
    FiniteBooleanRows.slice 582 32 (row 73 values) 4=true := by decide +kernel

private theorem slice_5 :
    FiniteBooleanRows.slice 582 32 (row 73 values) 5=true := by decide +kernel

private theorem slice_6 :
    FiniteBooleanRows.slice 582 32 (row 73 values) 6=true := by decide +kernel

private theorem slice_7 :
    FiniteBooleanRows.slice 582 32 (row 73 values) 7=true := by decide +kernel

private theorem slice_8 :
    FiniteBooleanRows.slice 582 32 (row 73 values) 8=true := by decide +kernel

private theorem slice_9 :
    FiniteBooleanRows.slice 582 32 (row 73 values) 9=true := by decide +kernel

private theorem slice_10 :
    FiniteBooleanRows.slice 582 32 (row 73 values) 10=true := by decide +kernel

private theorem slice_11 :
    FiniteBooleanRows.slice 582 32 (row 73 values) 11=true := by decide +kernel

private theorem slice_12 :
    FiniteBooleanRows.slice 582 32 (row 73 values) 12=true := by decide +kernel

private theorem slice_13 :
    FiniteBooleanRows.slice 582 32 (row 73 values) 13=true := by decide +kernel

private theorem slice_14 :
    FiniteBooleanRows.slice 582 32 (row 73 values) 14=true := by decide +kernel

private theorem slice_15 :
    FiniteBooleanRows.slice 582 32 (row 73 values) 15=true := by decide +kernel

private theorem slice_16 :
    FiniteBooleanRows.slice 582 32 (row 73 values) 16=true := by decide +kernel

private theorem slice_17 :
    FiniteBooleanRows.slice 582 32 (row 73 values) 17=true := by decide +kernel

private theorem slice_18 :
    FiniteBooleanRows.slice 582 32 (row 73 values) 18=true := by decide +kernel

private theorem rows : (List.range (order 73+1)).all (row 73 values)=true := by
  apply FiniteBooleanRows.of_slices (width := 32) (by decide)
  intro i within
  change i<19 at within
  have possible : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14
    ∨ i=15 ∨ i=16 ∨ i=17 ∨ i=18 := by omega
  rcases possible with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl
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

theorem profile : Nonempty (Profile 73) :=
  profile_from_rows 73 values rows (by decide +kernel)

#print axioms profile

end Erdos556External.Even47ProfileData73
