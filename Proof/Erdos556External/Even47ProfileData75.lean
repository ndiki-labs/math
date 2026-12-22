module
import all Erdos556External.Even47ProfileWitness
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini. Private profile certificate for the half-length 75. -/
namespace Erdos556External.Even47ProfileData75

open Erdos556External.Even47Numerics
open Erdos556External.Even47ProfileWitness
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def values (s : Nat) : Nat :=
  if s<299 then
    if s<149 then
      if s<74 then
        if s<37 then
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
              if s<32 then
                if s<29 then
                  351+27*(s-27)
                else
                  if s<30 then
                    406
                  else
                    435+30*(s-30)
              else
                if s<34 then
                  496+32*(s-32)
                else
                  if s<35 then
                    561
                  else
                    595+35*(s-35)
        else
          if s<55 then
            if s<46 then
              if s<41 then
                if s<39 then
                  666+37*(s-37)
                else
                  741+39*(s-39)
              else
                if s<43 then
                  820+41*(s-41)
                else
                  if s<44 then
                    903
                  else
                    946+44*(s-44)
            else
              if s<50 then
                if s<48 then
                  1035+46*(s-46)
                else
                  1128+48*(s-48)
              else
                if s<52 then
                  1225+50*(s-50)
                else
                  if s<53 then
                    1326
                  else
                    1378+53*(s-53)
          else
            if s<64 then
              if s<59 then
                if s<57 then
                  1485+55*(s-55)
                else
                  1596+57*(s-57)
              else
                if s<61 then
                  1711+59*(s-59)
                else
                  if s<62 then
                    1830
                  else
                    1891+62*(s-62)
            else
              if s<69 then
                if s<66 then
                  2016+64*(s-64)
                else
                  if s<67 then
                    2145
                  else
                    2211+67*(s-67)
              else
                if s<71 then
                  2346+69*(s-69)
                else
                  if s<72 then
                    2485
                  else
                    2556+72*(s-72)
      else
        if s<111 then
          if s<92 then
            if s<83 then
              if s<78 then
                if s<76 then
                  2701+74*(s-74)
                else
                  2850+76*(s-76)
              else
                if s<80 then
                  3003+78*(s-78)
                else
                  if s<81 then
                    3160
                  else
                    3240+81*(s-81)
            else
              if s<87 then
                if s<85 then
                  3403+83*(s-83)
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
            if s<101 then
              if s<96 then
                if s<94 then
                  4186+92*(s-92)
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
          if s<130 then
            if s<120 then
              if s<115 then
                if s<113 then
                  6105+111*(s-111)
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
            if s<139 then
              if s<134 then
                if s<132 then
                  8385+130*(s-130)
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
      if s<224 then
        if s<186 then
          if s<167 then
            if s<158 then
              if s<153 then
                if s<151 then
                  11026+1*(s-149)
                else
                  11029+3*(s-151)
              else
                if s<155 then
                  11036+5*(s-153)
                else
                  if s<156 then
                    11047
                  else
                    11054+8*(s-156)
            else
              if s<162 then
                if s<160 then
                  11071+10*(s-158)
                else
                  11092+12*(s-160)
              else
                if s<164 then
                  11117+14*(s-162)
                else
                  if s<165 then
                    11146
                  else
                    11162+17*(s-165)
          else
            if s<176 then
              if s<171 then
                if s<169 then
                  11197+19*(s-167)
                else
                  11236+21*(s-169)
              else
                if s<173 then
                  11279+23*(s-171)
                else
                  if s<174 then
                    11326
                  else
                    11351+26*(s-174)
            else
              if s<181 then
                if s<178 then
                  11404+28*(s-176)
                else
                  if s<179 then
                    11461
                  else
                    11491+31*(s-179)
              else
                if s<183 then
                  11554+33*(s-181)
                else
                  if s<184 then
                    11621
                  else
                    11656+36*(s-184)
        else
          if s<205 then
            if s<195 then
              if s<190 then
                if s<188 then
                  11729+38*(s-186)
                else
                  11806+40*(s-188)
              else
                if s<192 then
                  11887+42*(s-190)
                else
                  if s<193 then
                    11972
                  else
                    12016+45*(s-193)
            else
              if s<200 then
                if s<197 then
                  12107+47*(s-195)
                else
                  if s<198 then
                    12202
                  else
                    12251+50*(s-198)
              else
                if s<202 then
                  12352+52*(s-200)
                else
                  if s<203 then
                    12457
                  else
                    12511+55*(s-203)
          else
            if s<214 then
              if s<209 then
                if s<207 then
                  12622+57*(s-205)
                else
                  12737+59*(s-207)
              else
                if s<211 then
                  12856+61*(s-209)
                else
                  if s<212 then
                    12979
                  else
                    13042+64*(s-212)
            else
              if s<219 then
                if s<216 then
                  13171+66*(s-214)
                else
                  if s<217 then
                    13304
                  else
                    13372+69*(s-217)
              else
                if s<221 then
                  13511+71*(s-219)
                else
                  if s<222 then
                    13654
                  else
                    13727+74*(s-222)
      else
        if s<261 then
          if s<242 then
            if s<233 then
              if s<228 then
                if s<226 then
                  13876+76*(s-224)
                else
                  14029+78*(s-226)
              else
                if s<230 then
                  14186+80*(s-228)
                else
                  if s<231 then
                    14347
                  else
                    14429+83*(s-231)
            else
              if s<237 then
                if s<235 then
                  14596+85*(s-233)
                else
                  14767+87*(s-235)
              else
                if s<239 then
                  14942+89*(s-237)
                else
                  if s<240 then
                    15121
                  else
                    15212+92*(s-240)
          else
            if s<251 then
              if s<246 then
                if s<244 then
                  15397+94*(s-242)
                else
                  15586+96*(s-244)
              else
                if s<248 then
                  15779+98*(s-246)
                else
                  if s<249 then
                    15976
                  else
                    16076+101*(s-249)
            else
              if s<256 then
                if s<253 then
                  16279+103*(s-251)
                else
                  if s<254 then
                    16486
                  else
                    16591+106*(s-254)
              else
                if s<258 then
                  16804+108*(s-256)
                else
                  if s<259 then
                    17021
                  else
                    17131+111*(s-259)
        else
          if s<280 then
            if s<270 then
              if s<265 then
                if s<263 then
                  17354+113*(s-261)
                else
                  17581+115*(s-263)
              else
                if s<267 then
                  17812+117*(s-265)
                else
                  if s<268 then
                    18047
                  else
                    18166+120*(s-268)
            else
              if s<275 then
                if s<272 then
                  18407+122*(s-270)
                else
                  if s<273 then
                    18652
                  else
                    18776+125*(s-273)
              else
                if s<277 then
                  19027+127*(s-275)
                else
                  if s<278 then
                    19282
                  else
                    19411+130*(s-278)
          else
            if s<289 then
              if s<284 then
                if s<282 then
                  19672+132*(s-280)
                else
                  19937+134*(s-282)
              else
                if s<286 then
                  20206+136*(s-284)
                else
                  if s<287 then
                    20479
                  else
                    20617+139*(s-287)
            else
              if s<294 then
                if s<291 then
                  20896+141*(s-289)
                else
                  if s<292 then
                    21179
                  else
                    21322+144*(s-292)
              else
                if s<296 then
                  21611+146*(s-294)
                else
                  if s<297 then
                    21904
                  else
                    22052+149*(s-297)
  else
    if s<448 then
      if s<373 then
        if s<336 then
          if s<317 then
            if s<308 then
              if s<303 then
                if s<301 then
                  22403+80*(s-299)
                else
                  22564+81*(s-301)
              else
                if s<305 then
                  22726+81*(s-303)
                else
                  22889+82*(s-305)
            else
              if s<312 then
                23135+83*(s-308)
              else
                23467+84*(s-312)
          else
            if s<326 then
              if s<321 then
                23888+85*(s-317)
              else
                if s<323 then
                  24229+86*(s-321)
                else
                  if s<324 then
                    24401
                  else
                    24487+87*(s-324)
            else
              if s<331 then
                if s<328 then
                  24661+87*(s-326)
                else
                  24835+88*(s-328)
              else
                if s<333 then
                  25099+88*(s-331)
                else
                  25276+89*(s-333)
        else
          if s<354 then
            if s<345 then
              if s<340 then
                25543+90*(s-336)
              else
                25903+91*(s-340)
            else
              if s<349 then
                26359+92*(s-345)
              else
                if s<351 then
                  26728+93*(s-349)
                else
                  if s<352 then
                    26914
                  else
                    27007+94*(s-352)
          else
            if s<363 then
              if s<358 then
                if s<356 then
                  27195+94*(s-354)
                else
                  27383+95*(s-356)
              else
                if s<360 then
                  27573+95*(s-358)
                else
                  27763+96*(s-360)
            else
              if s<368 then
                if s<365 then
                  28051+96*(s-363)
                else
                  28244+97*(s-365)
              else
                28535+98*(s-368)
      else
        if s<410 then
          if s<391 then
            if s<382 then
              if s<377 then
                29026+99*(s-373)
              else
                if s<379 then
                  29423+100*(s-377)
                else
                  if s<380 then
                    29623
                  else
                    29723+101*(s-380)
            else
              if s<386 then
                if s<384 then
                  29925+101*(s-382)
                else
                  30127+102*(s-384)
              else
                if s<388 then
                  30331+102*(s-386)
                else
                  30535+103*(s-388)
          else
            if s<400 then
              if s<395 then
                if s<393 then
                  30844+103*(s-391)
                else
                  31051+104*(s-393)
              else
                if s<397 then
                  31259+104*(s-395)
                else
                  31468+105*(s-397)
            else
              if s<405 then
                31783+106*(s-400)
              else
                if s<407 then
                  32314+107*(s-405)
                else
                  if s<408 then
                    32528
                  else
                    32635+108*(s-408)
        else
          if s<429 then
            if s<419 then
              if s<414 then
                if s<412 then
                  32851+108*(s-410)
                else
                  33067+109*(s-412)
              else
                if s<416 then
                  33285+109*(s-414)
                else
                  33503+110*(s-416)
            else
              if s<424 then
                if s<421 then
                  33833+110*(s-419)
                else
                  34054+111*(s-421)
              else
                34387+112*(s-424)
          else
            if s<438 then
              if s<433 then
                34948+113*(s-429)
              else
                if s<435 then
                  35401+114*(s-433)
                else
                  if s<436 then
                    35629
                  else
                    35743+115*(s-436)
            else
              if s<443 then
                if s<440 then
                  35973+115*(s-438)
                else
                  36203+116*(s-440)
              else
                if s<445 then
                  36551+116*(s-443)
                else
                  36784+117*(s-445)
    else
      if s<523 then
        if s<485 then
          if s<466 then
            if s<457 then
              if s<452 then
                37135+118*(s-448)
              else
                37607+119*(s-452)
            else
              if s<461 then
                38203+120*(s-457)
              else
                if s<463 then
                  38684+121*(s-461)
                else
                  if s<464 then
                    38926
                  else
                    39047+122*(s-464)
          else
            if s<475 then
              if s<470 then
                if s<468 then
                  39291+122*(s-466)
                else
                  39535+123*(s-468)
              else
                if s<472 then
                  39781+123*(s-470)
                else
                  40027+124*(s-472)
            else
              if s<480 then
                if s<477 then
                  40399+124*(s-475)
                else
                  40648+125*(s-477)
              else
                41023+126*(s-480)
        else
          if s<504 then
            if s<494 then
              if s<489 then
                41654+127*(s-485)
              else
                if s<491 then
                  42163+128*(s-489)
                else
                  if s<492 then
                    42419
                  else
                    42547+129*(s-492)
            else
              if s<499 then
                if s<496 then
                  42805+129*(s-494)
                else
                  43063+130*(s-496)
              else
                if s<501 then
                  43453+130*(s-499)
                else
                  43714+131*(s-501)
          else
            if s<513 then
              if s<508 then
                44107+132*(s-504)
              else
                44635+133*(s-508)
            else
              if s<518 then
                if s<515 then
                  45301+134*(s-513)
                else
                  if s<516 then
                    45569
                  else
                    45703+135*(s-516)
              else
                if s<520 then
                  45973+135*(s-518)
                else
                  46243+136*(s-520)
      else
        if s<560 then
          if s<541 then
            if s<532 then
              if s<527 then
                if s<525 then
                  46651+136*(s-523)
                else
                  46924+137*(s-525)
              else
                if s<529 then
                  47198+137*(s-527)
                else
                  47473+138*(s-529)
            else
              if s<536 then
                47887+139*(s-532)
              else
                48443+140*(s-536)
          else
            if s<550 then
              if s<545 then
                49144+141*(s-541)
              else
                if s<547 then
                  49709+142*(s-545)
                else
                  if s<548 then
                    49993
                  else
                    50135+143*(s-548)
            else
              if s<555 then
                if s<552 then
                  50421+143*(s-550)
                else
                  50707+144*(s-552)
              else
                if s<557 then
                  51139+144*(s-555)
                else
                  if s<558 then
                    51428
                  else
                    51573+155*(s-558)
        else
          if s<579 then
            if s<569 then
              if s<564 then
                if s<562 then
                  51885+157*(s-560)
                else
                  52199+158*(s-562)
              else
                if s<566 then
                  52515+158*(s-564)
                else
                  if s<567 then
                    52831
                  else
                    52989+159*(s-567)
            else
              if s<574 then
                if s<571 then
                  53307+159*(s-569)
                else
                  if s<572 then
                    53626
                  else
                    53785+160*(s-572)
              else
                if s<576 then
                  54105+161*(s-574)
                else
                  54426+161*(s-576)
          else
            if s<588 then
              if s<583 then
                54909+162*(s-579)
              else
                if s<585 then
                  55557+162*(s-583)
                else
                  55882+163*(s-585)
            else
              if s<593 then
                if s<590 then
                  56371+164*(s-588)
                else
                  if s<591 then
                    56698
                  else
                    56862+165*(s-591)
              else
                57191+165*(s-593)

private theorem slice_0 :
    FiniteBooleanRows.slice 598 32 (row 75 values) 0=true := by decide +kernel

private theorem slice_1 :
    FiniteBooleanRows.slice 598 32 (row 75 values) 1=true := by decide +kernel

private theorem slice_2 :
    FiniteBooleanRows.slice 598 32 (row 75 values) 2=true := by decide +kernel

private theorem slice_3 :
    FiniteBooleanRows.slice 598 32 (row 75 values) 3=true := by decide +kernel

private theorem slice_4 :
    FiniteBooleanRows.slice 598 32 (row 75 values) 4=true := by decide +kernel

private theorem slice_5 :
    FiniteBooleanRows.slice 598 32 (row 75 values) 5=true := by decide +kernel

private theorem slice_6 :
    FiniteBooleanRows.slice 598 32 (row 75 values) 6=true := by decide +kernel

private theorem slice_7 :
    FiniteBooleanRows.slice 598 32 (row 75 values) 7=true := by decide +kernel

private theorem slice_8 :
    FiniteBooleanRows.slice 598 32 (row 75 values) 8=true := by decide +kernel

private theorem slice_9 :
    FiniteBooleanRows.slice 598 32 (row 75 values) 9=true := by decide +kernel

private theorem slice_10 :
    FiniteBooleanRows.slice 598 32 (row 75 values) 10=true := by decide +kernel

private theorem slice_11 :
    FiniteBooleanRows.slice 598 32 (row 75 values) 11=true := by decide +kernel

private theorem slice_12 :
    FiniteBooleanRows.slice 598 32 (row 75 values) 12=true := by decide +kernel

private theorem slice_13 :
    FiniteBooleanRows.slice 598 32 (row 75 values) 13=true := by decide +kernel

private theorem slice_14 :
    FiniteBooleanRows.slice 598 32 (row 75 values) 14=true := by decide +kernel

private theorem slice_15 :
    FiniteBooleanRows.slice 598 32 (row 75 values) 15=true := by decide +kernel

private theorem slice_16 :
    FiniteBooleanRows.slice 598 32 (row 75 values) 16=true := by decide +kernel

private theorem slice_17 :
    FiniteBooleanRows.slice 598 32 (row 75 values) 17=true := by decide +kernel

private theorem slice_18 :
    FiniteBooleanRows.slice 598 32 (row 75 values) 18=true := by decide +kernel

private theorem rows : (List.range (order 75+1)).all (row 75 values)=true := by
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

theorem profile : Nonempty (Profile 75) :=
  profile_from_rows 75 values rows (by decide +kernel)

#print axioms profile

end Erdos556External.Even47ProfileData75
