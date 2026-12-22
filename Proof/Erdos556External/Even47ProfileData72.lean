module
import all Erdos556External.Even47ProfileWitness
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini. Private profile certificate for the half-length 72. -/
namespace Erdos556External.Even47ProfileData72

open Erdos556External.Even47Numerics
open Erdos556External.Even47ProfileWitness
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def values (s : Nat) : Nat :=
  if s<287 then
    if s<143 then
      if s<71 then
        if s<35 then
          if s<17 then
            if s<8 then
              if s<4 then
                if s<2 then
                  0+0*(s-0)
                else
                  1+2*(s-2)
              else
                if s<6 then
                  6+4*(s-4)
                else
                  15+6*(s-6)
            else
              if s<12 then
                if s<10 then
                  28+8*(s-8)
                else
                  45+10*(s-10)
              else
                if s<14 then
                  66+12*(s-12)
                else
                  if s<15 then
                    91
                  else
                    105+15*(s-15)
          else
            if s<26 then
              if s<21 then
                if s<19 then
                  136+17*(s-17)
                else
                  171+19*(s-19)
              else
                if s<23 then
                  210+21*(s-21)
                else
                  if s<24 then
                    253
                  else
                    276+24*(s-24)
            else
              if s<30 then
                if s<28 then
                  325+26*(s-26)
                else
                  378+28*(s-28)
              else
                if s<32 then
                  435+30*(s-30)
                else
                  if s<33 then
                    496
                  else
                    528+33*(s-33)
        else
          if s<53 then
            if s<44 then
              if s<39 then
                if s<37 then
                  595+35*(s-35)
                else
                  666+37*(s-37)
              else
                if s<41 then
                  741+39*(s-39)
                else
                  if s<42 then
                    820
                  else
                    861+42*(s-42)
            else
              if s<48 then
                if s<46 then
                  946+44*(s-44)
                else
                  1035+46*(s-46)
              else
                if s<50 then
                  1128+48*(s-48)
                else
                  if s<51 then
                    1225
                  else
                    1275+51*(s-51)
          else
            if s<62 then
              if s<57 then
                if s<55 then
                  1378+53*(s-53)
                else
                  1485+55*(s-55)
              else
                if s<59 then
                  1596+57*(s-57)
                else
                  if s<60 then
                    1711
                  else
                    1770+60*(s-60)
            else
              if s<66 then
                if s<64 then
                  1891+62*(s-62)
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
        if s<107 then
          if s<89 then
            if s<80 then
              if s<75 then
                if s<73 then
                  2485+71*(s-71)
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
              if s<84 then
                if s<82 then
                  3160+80*(s-80)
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
            if s<98 then
              if s<93 then
                if s<91 then
                  3916+89*(s-89)
                else
                  4095+91*(s-91)
              else
                if s<95 then
                  4278+93*(s-93)
                else
                  if s<96 then
                    4465
                  else
                    4560+96*(s-96)
            else
              if s<102 then
                if s<100 then
                  4753+98*(s-98)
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
          if s<125 then
            if s<116 then
              if s<111 then
                if s<109 then
                  5671+107*(s-107)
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
            if s<134 then
              if s<129 then
                if s<127 then
                  7750+125*(s-125)
                else
                  8001+127*(s-127)
              else
                if s<131 then
                  8256+129*(s-129)
                else
                  if s<132 then
                    8515
                  else
                    8646+132*(s-132)
            else
              if s<138 then
                if s<136 then
                  8911+134*(s-134)
                else
                  9180+136*(s-136)
              else
                if s<140 then
                  9453+138*(s-138)
                else
                  if s<141 then
                    9730
                  else
                    9870+141*(s-141)
    else
      if s<215 then
        if s<179 then
          if s<161 then
            if s<152 then
              if s<147 then
                if s<145 then
                  10153+1*(s-143)
                else
                  10156+3*(s-145)
              else
                if s<149 then
                  10163+5*(s-147)
                else
                  if s<150 then
                    10174
                  else
                    10181+8*(s-150)
            else
              if s<156 then
                if s<154 then
                  10198+10*(s-152)
                else
                  10219+12*(s-154)
              else
                if s<158 then
                  10244+14*(s-156)
                else
                  if s<159 then
                    10273
                  else
                    10289+17*(s-159)
          else
            if s<170 then
              if s<165 then
                if s<163 then
                  10324+19*(s-161)
                else
                  10363+21*(s-163)
              else
                if s<167 then
                  10406+23*(s-165)
                else
                  if s<168 then
                    10453
                  else
                    10478+26*(s-168)
            else
              if s<174 then
                if s<172 then
                  10531+28*(s-170)
                else
                  10588+30*(s-172)
              else
                if s<176 then
                  10649+32*(s-174)
                else
                  if s<177 then
                    10714
                  else
                    10748+35*(s-177)
        else
          if s<197 then
            if s<188 then
              if s<183 then
                if s<181 then
                  10819+37*(s-179)
                else
                  10894+39*(s-181)
              else
                if s<185 then
                  10973+41*(s-183)
                else
                  if s<186 then
                    11056
                  else
                    11099+44*(s-186)
            else
              if s<192 then
                if s<190 then
                  11188+46*(s-188)
                else
                  11281+48*(s-190)
              else
                if s<194 then
                  11378+50*(s-192)
                else
                  if s<195 then
                    11479
                  else
                    11531+53*(s-195)
          else
            if s<206 then
              if s<201 then
                if s<199 then
                  11638+55*(s-197)
                else
                  11749+57*(s-199)
              else
                if s<203 then
                  11864+59*(s-201)
                else
                  if s<204 then
                    11983
                  else
                    12044+62*(s-204)
            else
              if s<210 then
                if s<208 then
                  12169+64*(s-206)
                else
                  12298+66*(s-208)
              else
                if s<212 then
                  12431+68*(s-210)
                else
                  if s<213 then
                    12568
                  else
                    12638+71*(s-213)
      else
        if s<251 then
          if s<233 then
            if s<224 then
              if s<219 then
                if s<217 then
                  12781+73*(s-215)
                else
                  12928+75*(s-217)
              else
                if s<221 then
                  13079+77*(s-219)
                else
                  if s<222 then
                    13234
                  else
                    13313+80*(s-222)
            else
              if s<228 then
                if s<226 then
                  13474+82*(s-224)
                else
                  13639+84*(s-226)
              else
                if s<230 then
                  13808+86*(s-228)
                else
                  if s<231 then
                    13981
                  else
                    14069+89*(s-231)
          else
            if s<242 then
              if s<237 then
                if s<235 then
                  14248+91*(s-233)
                else
                  14431+93*(s-235)
              else
                if s<239 then
                  14618+95*(s-237)
                else
                  if s<240 then
                    14809
                  else
                    14906+98*(s-240)
            else
              if s<246 then
                if s<244 then
                  15103+100*(s-242)
                else
                  15304+102*(s-244)
              else
                if s<248 then
                  15509+104*(s-246)
                else
                  if s<249 then
                    15718
                  else
                    15824+107*(s-249)
        else
          if s<269 then
            if s<260 then
              if s<255 then
                if s<253 then
                  16039+109*(s-251)
                else
                  16258+111*(s-253)
              else
                if s<257 then
                  16481+113*(s-255)
                else
                  if s<258 then
                    16708
                  else
                    16823+116*(s-258)
            else
              if s<264 then
                if s<262 then
                  17056+118*(s-260)
                else
                  17293+120*(s-262)
              else
                if s<266 then
                  17534+122*(s-264)
                else
                  if s<267 then
                    17779
                  else
                    17903+125*(s-267)
          else
            if s<278 then
              if s<273 then
                if s<271 then
                  18154+127*(s-269)
                else
                  18409+129*(s-271)
              else
                if s<275 then
                  18668+131*(s-273)
                else
                  if s<276 then
                    18931
                  else
                    19064+134*(s-276)
            else
              if s<282 then
                if s<280 then
                  19333+136*(s-278)
                else
                  19606+138*(s-280)
              else
                if s<284 then
                  19883+140*(s-282)
                else
                  if s<285 then
                    20164
                  else
                    20306+143*(s-285)
  else
    if s<430 then
      if s<358 then
        if s<322 then
          if s<304 then
            if s<295 then
              if s<291 then
                if s<289 then
                  20657+77*(s-287)
                else
                  20812+78*(s-289)
              else
                if s<293 then
                  20968+78*(s-291)
                else
                  21125+79*(s-293)
            else
              if s<299 then
                if s<297 then
                  21283+79*(s-295)
                else
                  21442+80*(s-297)
              else
                if s<301 then
                  21602+80*(s-299)
                else
                  21763+81*(s-301)
          else
            if s<313 then
              if s<308 then
                22006+82*(s-304)
              else
                22334+83*(s-308)
            else
              if s<317 then
                22750+84*(s-313)
              else
                if s<319 then
                  23087+85*(s-317)
                else
                  if s<320 then
                    23257
                  else
                    23342+86*(s-320)
        else
          if s<340 then
            if s<331 then
              if s<326 then
                if s<324 then
                  23514+86*(s-322)
                else
                  23686+87*(s-324)
              else
                if s<328 then
                  23860+87*(s-326)
                else
                  24034+88*(s-328)
            else
              if s<335 then
                if s<333 then
                  24298+88*(s-331)
                else
                  24475+89*(s-333)
              else
                if s<337 then
                  24653+89*(s-335)
                else
                  24832+90*(s-337)
          else
            if s<349 then
              if s<344 then
                25102+91*(s-340)
              else
                25466+92*(s-344)
            else
              if s<353 then
                25927+93*(s-349)
              else
                if s<355 then
                  26300+94*(s-353)
                else
                  if s<356 then
                    26488
                  else
                    26582+95*(s-356)
      else
        if s<394 then
          if s<376 then
            if s<367 then
              if s<362 then
                if s<360 then
                  26772+95*(s-358)
                else
                  26962+96*(s-360)
              else
                if s<364 then
                  27154+96*(s-362)
                else
                  27346+97*(s-364)
            else
              if s<371 then
                if s<369 then
                  27637+97*(s-367)
                else
                  27832+98*(s-369)
              else
                if s<373 then
                  28028+98*(s-371)
                else
                  28225+99*(s-373)
          else
            if s<385 then
              if s<380 then
                28522+100*(s-376)
              else
                28922+101*(s-380)
            else
              if s<389 then
                29428+102*(s-385)
              else
                if s<391 then
                  29837+103*(s-389)
                else
                  if s<392 then
                    30043
                  else
                    30146+104*(s-392)
        else
          if s<412 then
            if s<403 then
              if s<398 then
                if s<396 then
                  30354+104*(s-394)
                else
                  30562+105*(s-396)
              else
                if s<400 then
                  30772+105*(s-398)
                else
                  30982+106*(s-400)
            else
              if s<407 then
                if s<405 then
                  31300+106*(s-403)
                else
                  31513+107*(s-405)
              else
                if s<409 then
                  31727+107*(s-407)
                else
                  31942+108*(s-409)
          else
            if s<421 then
              if s<416 then
                32266+109*(s-412)
              else
                32702+110*(s-416)
            else
              if s<425 then
                33253+111*(s-421)
              else
                if s<427 then
                  33698+112*(s-425)
                else
                  if s<428 then
                    33922
                  else
                    34034+113*(s-428)
    else
      if s<502 then
        if s<466 then
          if s<448 then
            if s<439 then
              if s<434 then
                if s<432 then
                  34260+113*(s-430)
                else
                  34486+114*(s-432)
              else
                if s<436 then
                  34714+114*(s-434)
                else
                  34942+115*(s-436)
            else
              if s<443 then
                if s<441 then
                  35287+115*(s-439)
                else
                  35518+116*(s-441)
              else
                if s<445 then
                  35750+116*(s-443)
                else
                  35983+117*(s-445)
          else
            if s<457 then
              if s<452 then
                36334+118*(s-448)
              else
                36806+119*(s-452)
            else
              if s<461 then
                37402+120*(s-457)
              else
                if s<463 then
                  37883+121*(s-461)
                else
                  if s<464 then
                    38125
                  else
                    38246+122*(s-464)
        else
          if s<484 then
            if s<475 then
              if s<470 then
                if s<468 then
                  38490+122*(s-466)
                else
                  38734+123*(s-468)
              else
                if s<472 then
                  38980+123*(s-470)
                else
                  39226+124*(s-472)
            else
              if s<479 then
                if s<477 then
                  39598+124*(s-475)
                else
                  39847+125*(s-477)
              else
                if s<481 then
                  40097+125*(s-479)
                else
                  40348+126*(s-481)
          else
            if s<493 then
              if s<488 then
                40726+127*(s-484)
              else
                41234+128*(s-488)
            else
              if s<497 then
                41875+129*(s-493)
              else
                if s<499 then
                  42392+130*(s-497)
                else
                  if s<500 then
                    42652
                  else
                    42782+131*(s-500)
      else
        if s<538 then
          if s<520 then
            if s<511 then
              if s<506 then
                if s<504 then
                  43044+131*(s-502)
                else
                  43306+132*(s-504)
              else
                if s<508 then
                  43570+132*(s-506)
                else
                  43834+133*(s-508)
            else
              if s<515 then
                if s<513 then
                  44233+133*(s-511)
                else
                  44500+134*(s-513)
              else
                if s<517 then
                  44768+134*(s-515)
                else
                  45037+135*(s-517)
          else
            if s<529 then
              if s<524 then
                45442+136*(s-520)
              else
                45986+137*(s-524)
            else
              if s<533 then
                46672+138*(s-529)
              else
                if s<535 then
                  47225+139*(s-533)
                else
                  if s<536 then
                    47503
                  else
                    47642+140*(s-536)
        else
          if s<556 then
            if s<547 then
              if s<542 then
                if s<540 then
                  47922+140*(s-538)
                else
                  48202+141*(s-540)
              else
                if s<544 then
                  48484+145*(s-542)
                else
                  48781+152*(s-544)
            else
              if s<551 then
                if s<549 then
                  49238+153*(s-547)
                else
                  49544+154*(s-549)
              else
                if s<553 then
                  49852+154*(s-551)
                else
                  if s<554 then
                    50160
                  else
                    50314+155*(s-554)
          else
            if s<565 then
              if s<560 then
                if s<558 then
                  50624+155*(s-556)
                else
                  50934+156*(s-558)
              else
                if s<562 then
                  51245+156*(s-560)
                else
                  if s<563 then
                    51558
                  else
                    51714+157*(s-563)
            else
              if s<569 then
                if s<567 then
                  52028+157*(s-565)
                else
                  52342+158*(s-567)
              else
                if s<571 then
                  52658+158*(s-569)
                else
                  if s<572 then
                    52974
                  else
                    53132+159*(s-572)

private theorem slice_0 :
    FiniteBooleanRows.slice 574 32 (row 72 values) 0=true := by decide +kernel

private theorem slice_1 :
    FiniteBooleanRows.slice 574 32 (row 72 values) 1=true := by decide +kernel

private theorem slice_2 :
    FiniteBooleanRows.slice 574 32 (row 72 values) 2=true := by decide +kernel

private theorem slice_3 :
    FiniteBooleanRows.slice 574 32 (row 72 values) 3=true := by decide +kernel

private theorem slice_4 :
    FiniteBooleanRows.slice 574 32 (row 72 values) 4=true := by decide +kernel

private theorem slice_5 :
    FiniteBooleanRows.slice 574 32 (row 72 values) 5=true := by decide +kernel

private theorem slice_6 :
    FiniteBooleanRows.slice 574 32 (row 72 values) 6=true := by decide +kernel

private theorem slice_7 :
    FiniteBooleanRows.slice 574 32 (row 72 values) 7=true := by decide +kernel

private theorem slice_8 :
    FiniteBooleanRows.slice 574 32 (row 72 values) 8=true := by decide +kernel

private theorem slice_9 :
    FiniteBooleanRows.slice 574 32 (row 72 values) 9=true := by decide +kernel

private theorem slice_10 :
    FiniteBooleanRows.slice 574 32 (row 72 values) 10=true := by decide +kernel

private theorem slice_11 :
    FiniteBooleanRows.slice 574 32 (row 72 values) 11=true := by decide +kernel

private theorem slice_12 :
    FiniteBooleanRows.slice 574 32 (row 72 values) 12=true := by decide +kernel

private theorem slice_13 :
    FiniteBooleanRows.slice 574 32 (row 72 values) 13=true := by decide +kernel

private theorem slice_14 :
    FiniteBooleanRows.slice 574 32 (row 72 values) 14=true := by decide +kernel

private theorem slice_15 :
    FiniteBooleanRows.slice 574 32 (row 72 values) 15=true := by decide +kernel

private theorem slice_16 :
    FiniteBooleanRows.slice 574 32 (row 72 values) 16=true := by decide +kernel

private theorem slice_17 :
    FiniteBooleanRows.slice 574 32 (row 72 values) 17=true := by decide +kernel

private theorem rows : (List.range (order 72+1)).all (row 72 values)=true := by
  apply FiniteBooleanRows.of_slices (width := 32) (by decide)
  intro i within
  change i<18 at within
  have possible : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14
    ∨ i=15 ∨ i=16 ∨ i=17 := by omega
  rcases possible with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl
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

theorem profile : Nonempty (Profile 72) :=
  profile_from_rows 72 values rows (by decide +kernel)

#print axioms profile

end Erdos556External.Even47ProfileData72
