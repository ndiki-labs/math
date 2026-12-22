module
import all Erdos556External.Even47ProfileWitness
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini. Private profile certificate for the half-length 64. -/
namespace Erdos556External.Even47ProfileData64

open Erdos556External.Even47Numerics
open Erdos556External.Even47ProfileWitness
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def values (s : Nat) : Nat :=
  if s<255 then
    if s<127 then
      if s<63 then
        if s<31 then
          if s<15 then
            if s<7 then
              if s<3 then
                if s<1 then
                  0
                else
                  0+1*(s-1)
              else
                if s<5 then
                  3+3*(s-3)
                else
                  10+5*(s-5)
            else
              if s<11 then
                if s<9 then
                  21+7*(s-7)
                else
                  36+9*(s-9)
              else
                if s<13 then
                  55+11*(s-11)
                else
                  78+13*(s-13)
          else
            if s<23 then
              if s<19 then
                if s<17 then
                  105+15*(s-15)
                else
                  136+17*(s-17)
              else
                if s<21 then
                  171+19*(s-19)
                else
                  210+21*(s-21)
            else
              if s<27 then
                if s<25 then
                  253+23*(s-23)
                else
                  300+25*(s-25)
              else
                if s<29 then
                  351+27*(s-27)
                else
                  406+29*(s-29)
        else
          if s<47 then
            if s<39 then
              if s<35 then
                if s<33 then
                  465+31*(s-31)
                else
                  528+33*(s-33)
              else
                if s<37 then
                  595+35*(s-35)
                else
                  666+37*(s-37)
            else
              if s<43 then
                if s<41 then
                  741+39*(s-39)
                else
                  820+41*(s-41)
              else
                if s<45 then
                  903+43*(s-43)
                else
                  990+45*(s-45)
          else
            if s<55 then
              if s<51 then
                if s<49 then
                  1081+47*(s-47)
                else
                  1176+49*(s-49)
              else
                if s<53 then
                  1275+51*(s-51)
                else
                  1378+53*(s-53)
            else
              if s<59 then
                if s<57 then
                  1485+55*(s-55)
                else
                  1596+57*(s-57)
              else
                if s<61 then
                  1711+59*(s-59)
                else
                  1830+61*(s-61)
      else
        if s<95 then
          if s<79 then
            if s<71 then
              if s<67 then
                if s<65 then
                  1953+63*(s-63)
                else
                  2080+65*(s-65)
              else
                if s<69 then
                  2211+67*(s-67)
                else
                  2346+69*(s-69)
            else
              if s<75 then
                if s<73 then
                  2485+71*(s-71)
                else
                  2628+73*(s-73)
              else
                if s<77 then
                  2775+75*(s-75)
                else
                  2926+77*(s-77)
          else
            if s<87 then
              if s<83 then
                if s<81 then
                  3081+79*(s-79)
                else
                  3240+81*(s-81)
              else
                if s<85 then
                  3403+83*(s-83)
                else
                  3570+85*(s-85)
            else
              if s<91 then
                if s<89 then
                  3741+87*(s-87)
                else
                  3916+89*(s-89)
              else
                if s<93 then
                  4095+91*(s-91)
                else
                  4278+93*(s-93)
        else
          if s<111 then
            if s<103 then
              if s<99 then
                if s<97 then
                  4465+95*(s-95)
                else
                  4656+97*(s-97)
              else
                if s<101 then
                  4851+99*(s-99)
                else
                  5050+101*(s-101)
            else
              if s<107 then
                if s<105 then
                  5253+103*(s-103)
                else
                  5460+105*(s-105)
              else
                if s<109 then
                  5671+107*(s-107)
                else
                  5886+109*(s-109)
          else
            if s<119 then
              if s<115 then
                if s<113 then
                  6105+111*(s-111)
                else
                  6328+113*(s-113)
              else
                if s<117 then
                  6555+115*(s-115)
                else
                  6786+117*(s-117)
            else
              if s<123 then
                if s<121 then
                  7021+119*(s-119)
                else
                  7260+121*(s-121)
              else
                if s<125 then
                  7503+123*(s-123)
                else
                  7750+125*(s-125)
    else
      if s<191 then
        if s<159 then
          if s<143 then
            if s<135 then
              if s<131 then
                if s<129 then
                  8001+1*(s-127)
                else
                  8004+3*(s-129)
              else
                if s<133 then
                  8011+5*(s-131)
                else
                  8022+7*(s-133)
            else
              if s<139 then
                if s<137 then
                  8037+9*(s-135)
                else
                  8056+11*(s-137)
              else
                if s<141 then
                  8079+13*(s-139)
                else
                  8106+15*(s-141)
          else
            if s<151 then
              if s<147 then
                if s<145 then
                  8137+17*(s-143)
                else
                  8172+19*(s-145)
              else
                if s<149 then
                  8211+21*(s-147)
                else
                  8254+23*(s-149)
            else
              if s<155 then
                if s<153 then
                  8301+25*(s-151)
                else
                  8352+27*(s-153)
              else
                if s<157 then
                  8407+29*(s-155)
                else
                  8466+31*(s-157)
        else
          if s<175 then
            if s<167 then
              if s<163 then
                if s<161 then
                  8529+33*(s-159)
                else
                  8596+35*(s-161)
              else
                if s<165 then
                  8667+37*(s-163)
                else
                  8742+39*(s-165)
            else
              if s<171 then
                if s<169 then
                  8821+41*(s-167)
                else
                  8904+43*(s-169)
              else
                if s<173 then
                  8991+45*(s-171)
                else
                  9082+47*(s-173)
          else
            if s<183 then
              if s<179 then
                if s<177 then
                  9177+49*(s-175)
                else
                  9276+51*(s-177)
              else
                if s<181 then
                  9379+53*(s-179)
                else
                  9486+55*(s-181)
            else
              if s<187 then
                if s<185 then
                  9597+57*(s-183)
                else
                  9712+59*(s-185)
              else
                if s<189 then
                  9831+61*(s-187)
                else
                  9954+63*(s-189)
      else
        if s<223 then
          if s<207 then
            if s<199 then
              if s<195 then
                if s<193 then
                  10081+65*(s-191)
                else
                  10212+67*(s-193)
              else
                if s<197 then
                  10347+69*(s-195)
                else
                  10486+71*(s-197)
            else
              if s<203 then
                if s<201 then
                  10629+73*(s-199)
                else
                  10776+75*(s-201)
              else
                if s<205 then
                  10927+77*(s-203)
                else
                  11082+79*(s-205)
          else
            if s<215 then
              if s<211 then
                if s<209 then
                  11241+81*(s-207)
                else
                  11404+83*(s-209)
              else
                if s<213 then
                  11571+85*(s-211)
                else
                  11742+87*(s-213)
            else
              if s<219 then
                if s<217 then
                  11917+89*(s-215)
                else
                  12096+91*(s-217)
              else
                if s<221 then
                  12279+93*(s-219)
                else
                  12466+95*(s-221)
        else
          if s<239 then
            if s<231 then
              if s<227 then
                if s<225 then
                  12657+97*(s-223)
                else
                  12852+99*(s-225)
              else
                if s<229 then
                  13051+101*(s-227)
                else
                  13254+103*(s-229)
            else
              if s<235 then
                if s<233 then
                  13461+105*(s-231)
                else
                  13672+107*(s-233)
              else
                if s<237 then
                  13887+109*(s-235)
                else
                  14106+111*(s-237)
          else
            if s<247 then
              if s<243 then
                if s<241 then
                  14329+113*(s-239)
                else
                  14556+115*(s-241)
              else
                if s<245 then
                  14787+117*(s-243)
                else
                  15022+119*(s-245)
            else
              if s<251 then
                if s<249 then
                  15261+121*(s-247)
                else
                  15504+123*(s-249)
              else
                if s<253 then
                  15751+125*(s-251)
                else
                  16002+127*(s-253)
  else
    if s<382 then
      if s<318 then
        if s<286 then
          if s<270 then
            if s<262 then
              if s<258 then
                if s<256 then
                  16353
                else
                  16422+70*(s-256)
              else
                if s<260 then
                  16562+70*(s-258)
                else
                  16702+71*(s-260)
            else
              if s<266 then
                if s<264 then
                  16844+71*(s-262)
                else
                  16986+72*(s-264)
              else
                if s<268 then
                  17130+72*(s-266)
                else
                  17274+73*(s-268)
          else
            if s<278 then
              if s<274 then
                if s<272 then
                  17420+73*(s-270)
                else
                  17566+74*(s-272)
              else
                if s<276 then
                  17714+74*(s-274)
                else
                  17862+75*(s-276)
            else
              if s<282 then
                if s<280 then
                  18012+75*(s-278)
                else
                  18162+76*(s-280)
              else
                if s<284 then
                  18314+76*(s-282)
                else
                  18466+77*(s-284)
        else
          if s<302 then
            if s<294 then
              if s<290 then
                if s<288 then
                  18620+77*(s-286)
                else
                  18774+78*(s-288)
              else
                if s<292 then
                  18930+78*(s-290)
                else
                  19086+79*(s-292)
            else
              if s<298 then
                if s<296 then
                  19244+79*(s-294)
                else
                  19402+80*(s-296)
              else
                if s<300 then
                  19562+80*(s-298)
                else
                  19722+81*(s-300)
          else
            if s<310 then
              if s<306 then
                if s<304 then
                  19884+81*(s-302)
                else
                  20046+82*(s-304)
              else
                if s<308 then
                  20210+82*(s-306)
                else
                  20374+83*(s-308)
            else
              if s<314 then
                if s<312 then
                  20540+83*(s-310)
                else
                  20706+84*(s-312)
              else
                if s<316 then
                  20874+84*(s-314)
                else
                  21042+85*(s-316)
      else
        if s<350 then
          if s<334 then
            if s<326 then
              if s<322 then
                if s<320 then
                  21212+85*(s-318)
                else
                  21382+86*(s-320)
              else
                if s<324 then
                  21554+86*(s-322)
                else
                  21726+87*(s-324)
            else
              if s<330 then
                if s<328 then
                  21900+87*(s-326)
                else
                  22074+88*(s-328)
              else
                if s<332 then
                  22250+88*(s-330)
                else
                  22426+89*(s-332)
          else
            if s<342 then
              if s<338 then
                if s<336 then
                  22604+89*(s-334)
                else
                  22782+90*(s-336)
              else
                if s<340 then
                  22962+90*(s-338)
                else
                  23142+91*(s-340)
            else
              if s<346 then
                if s<344 then
                  23324+91*(s-342)
                else
                  23506+92*(s-344)
              else
                if s<348 then
                  23690+92*(s-346)
                else
                  23874+93*(s-348)
        else
          if s<366 then
            if s<358 then
              if s<354 then
                if s<352 then
                  24060+93*(s-350)
                else
                  24246+94*(s-352)
              else
                if s<356 then
                  24434+94*(s-354)
                else
                  24622+95*(s-356)
            else
              if s<362 then
                if s<360 then
                  24812+95*(s-358)
                else
                  25002+96*(s-360)
              else
                if s<364 then
                  25194+96*(s-362)
                else
                  25386+97*(s-364)
          else
            if s<374 then
              if s<370 then
                if s<368 then
                  25580+97*(s-366)
                else
                  25774+98*(s-368)
              else
                if s<372 then
                  25970+98*(s-370)
                else
                  26166+99*(s-372)
            else
              if s<378 then
                if s<376 then
                  26364+99*(s-374)
                else
                  26562+100*(s-376)
              else
                if s<380 then
                  26762+100*(s-378)
                else
                  26962+101*(s-380)
    else
      if s<446 then
        if s<414 then
          if s<398 then
            if s<390 then
              if s<386 then
                if s<384 then
                  27164+101*(s-382)
                else
                  27366+102*(s-384)
              else
                if s<388 then
                  27570+102*(s-386)
                else
                  27774+103*(s-388)
            else
              if s<394 then
                if s<392 then
                  27980+103*(s-390)
                else
                  28186+104*(s-392)
              else
                if s<396 then
                  28394+104*(s-394)
                else
                  28602+105*(s-396)
          else
            if s<406 then
              if s<402 then
                if s<400 then
                  28812+105*(s-398)
                else
                  29022+106*(s-400)
              else
                if s<404 then
                  29234+106*(s-402)
                else
                  29446+107*(s-404)
            else
              if s<410 then
                if s<408 then
                  29660+107*(s-406)
                else
                  29874+108*(s-408)
              else
                if s<412 then
                  30090+108*(s-410)
                else
                  30306+109*(s-412)
        else
          if s<430 then
            if s<422 then
              if s<418 then
                if s<416 then
                  30524+109*(s-414)
                else
                  30742+110*(s-416)
              else
                if s<420 then
                  30962+110*(s-418)
                else
                  31182+111*(s-420)
            else
              if s<426 then
                if s<424 then
                  31404+111*(s-422)
                else
                  31626+112*(s-424)
              else
                if s<428 then
                  31850+112*(s-426)
                else
                  32074+113*(s-428)
          else
            if s<438 then
              if s<434 then
                if s<432 then
                  32300+113*(s-430)
                else
                  32526+114*(s-432)
              else
                if s<436 then
                  32754+114*(s-434)
                else
                  32982+115*(s-436)
            else
              if s<442 then
                if s<440 then
                  33212+115*(s-438)
                else
                  33442+116*(s-440)
              else
                if s<444 then
                  33674+116*(s-442)
                else
                  33906+117*(s-444)
      else
        if s<478 then
          if s<462 then
            if s<454 then
              if s<450 then
                if s<448 then
                  34140+117*(s-446)
                else
                  34374+118*(s-448)
              else
                if s<452 then
                  34610+118*(s-450)
                else
                  34846+119*(s-452)
            else
              if s<458 then
                if s<456 then
                  35084+119*(s-454)
                else
                  35322+120*(s-456)
              else
                if s<460 then
                  35562+120*(s-458)
                else
                  35802+121*(s-460)
          else
            if s<470 then
              if s<466 then
                if s<464 then
                  36044+121*(s-462)
                else
                  36286+122*(s-464)
              else
                if s<468 then
                  36530+122*(s-466)
                else
                  36774+123*(s-468)
            else
              if s<474 then
                if s<472 then
                  37020+123*(s-470)
                else
                  37266+124*(s-472)
              else
                if s<476 then
                  37514+124*(s-474)
                else
                  37762+125*(s-476)
        else
          if s<494 then
            if s<486 then
              if s<482 then
                if s<480 then
                  38012+125*(s-478)
                else
                  38262+126*(s-480)
              else
                if s<484 then
                  38514+126*(s-482)
                else
                  38766+127*(s-484)
            else
              if s<490 then
                if s<488 then
                  39020+127*(s-486)
                else
                  39274+128*(s-488)
              else
                if s<492 then
                  39530+128*(s-490)
                else
                  39786+129*(s-492)
          else
            if s<502 then
              if s<498 then
                if s<496 then
                  40044+129*(s-494)
                else
                  40302+130*(s-496)
              else
                if s<500 then
                  40562+130*(s-498)
                else
                  40822+131*(s-500)
            else
              if s<506 then
                if s<504 then
                  41084+131*(s-502)
                else
                  41346+137*(s-504)
              else
                41623+141*(s-506)

private theorem slice_0 :
    FiniteBooleanRows.slice 510 32 (row 64 values) 0=true := by decide +kernel

private theorem slice_1 :
    FiniteBooleanRows.slice 510 32 (row 64 values) 1=true := by decide +kernel

private theorem slice_2 :
    FiniteBooleanRows.slice 510 32 (row 64 values) 2=true := by decide +kernel

private theorem slice_3 :
    FiniteBooleanRows.slice 510 32 (row 64 values) 3=true := by decide +kernel

private theorem slice_4 :
    FiniteBooleanRows.slice 510 32 (row 64 values) 4=true := by decide +kernel

private theorem slice_5 :
    FiniteBooleanRows.slice 510 32 (row 64 values) 5=true := by decide +kernel

private theorem slice_6 :
    FiniteBooleanRows.slice 510 32 (row 64 values) 6=true := by decide +kernel

private theorem slice_7 :
    FiniteBooleanRows.slice 510 32 (row 64 values) 7=true := by decide +kernel

private theorem slice_8 :
    FiniteBooleanRows.slice 510 32 (row 64 values) 8=true := by decide +kernel

private theorem slice_9 :
    FiniteBooleanRows.slice 510 32 (row 64 values) 9=true := by decide +kernel

private theorem slice_10 :
    FiniteBooleanRows.slice 510 32 (row 64 values) 10=true := by decide +kernel

private theorem slice_11 :
    FiniteBooleanRows.slice 510 32 (row 64 values) 11=true := by decide +kernel

private theorem slice_12 :
    FiniteBooleanRows.slice 510 32 (row 64 values) 12=true := by decide +kernel

private theorem slice_13 :
    FiniteBooleanRows.slice 510 32 (row 64 values) 13=true := by decide +kernel

private theorem slice_14 :
    FiniteBooleanRows.slice 510 32 (row 64 values) 14=true := by decide +kernel

private theorem slice_15 :
    FiniteBooleanRows.slice 510 32 (row 64 values) 15=true := by decide +kernel

private theorem rows : (List.range (order 64+1)).all (row 64 values)=true := by
  apply FiniteBooleanRows.of_slices (width := 32) (by decide)
  intro i within
  change i<16 at within
  have possible : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14
    ∨ i=15 := by omega
  rcases possible with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl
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

theorem profile : Nonempty (Profile 64) :=
  profile_from_rows 64 values rows (by decide +kernel)

#print axioms profile

end Erdos556External.Even47ProfileData64
