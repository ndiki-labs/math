module
import all Erdos556External.Even47ProfileWitness
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini. Private profile certificate for the half-length 70. -/
namespace Erdos556External.Even47ProfileData70

open Erdos556External.Even47Numerics
open Erdos556External.Even47ProfileWitness
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def values (s : Nat) : Nat :=
  if s<279 then
    if s<139 then
      if s<69 then
        if s<34 then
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
            if s<25 then
              if s<21 then
                if s<19 then
                  136+17*(s-17)
                else
                  171+19*(s-19)
              else
                if s<23 then
                  210+21*(s-21)
                else
                  253+23*(s-23)
            else
              if s<29 then
                if s<27 then
                  300+25*(s-25)
                else
                  351+27*(s-27)
              else
                if s<31 then
                  406+29*(s-29)
                else
                  if s<32 then
                    465
                  else
                    496+32*(s-32)
        else
          if s<51 then
            if s<42 then
              if s<38 then
                if s<36 then
                  561+34*(s-34)
                else
                  630+36*(s-36)
              else
                if s<40 then
                  703+38*(s-38)
                else
                  780+40*(s-40)
            else
              if s<46 then
                if s<44 then
                  861+42*(s-42)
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
            if s<60 then
              if s<55 then
                if s<53 then
                  1275+51*(s-51)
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
              if s<64 then
                if s<62 then
                  1770+60*(s-60)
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
        if s<104 then
          if s<86 then
            if s<77 then
              if s<73 then
                if s<71 then
                  2346+69*(s-69)
                else
                  2485+71*(s-71)
              else
                if s<75 then
                  2628+73*(s-73)
                else
                  2775+75*(s-75)
            else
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
            if s<95 then
              if s<90 then
                if s<88 then
                  3655+86*(s-86)
                else
                  3828+88*(s-88)
              else
                if s<92 then
                  4005+90*(s-90)
                else
                  if s<93 then
                    4186
                  else
                    4278+93*(s-93)
            else
              if s<99 then
                if s<97 then
                  4465+95*(s-95)
                else
                  4656+97*(s-97)
              else
                if s<101 then
                  4851+99*(s-99)
                else
                  if s<102 then
                    5050
                  else
                    5151+102*(s-102)
        else
          if s<121 then
            if s<112 then
              if s<108 then
                if s<106 then
                  5356+104*(s-104)
                else
                  5565+106*(s-106)
              else
                if s<110 then
                  5778+108*(s-108)
                else
                  5995+110*(s-110)
            else
              if s<116 then
                if s<114 then
                  6216+112*(s-112)
                else
                  6441+114*(s-114)
              else
                if s<118 then
                  6670+116*(s-116)
                else
                  if s<119 then
                    6903
                  else
                    7021+119*(s-119)
          else
            if s<130 then
              if s<125 then
                if s<123 then
                  7260+121*(s-121)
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
      if s<209 then
        if s<174 then
          if s<156 then
            if s<147 then
              if s<143 then
                if s<141 then
                  9591+1*(s-139)
                else
                  9594+3*(s-141)
              else
                if s<145 then
                  9601+5*(s-143)
                else
                  9612+7*(s-145)
            else
              if s<151 then
                if s<149 then
                  9627+9*(s-147)
                else
                  9646+11*(s-149)
              else
                if s<153 then
                  9669+13*(s-151)
                else
                  if s<154 then
                    9696
                  else
                    9711+16*(s-154)
          else
            if s<165 then
              if s<160 then
                if s<158 then
                  9744+18*(s-156)
                else
                  9781+20*(s-158)
              else
                if s<162 then
                  9822+22*(s-160)
                else
                  if s<163 then
                    9867
                  else
                    9891+25*(s-163)
            else
              if s<169 then
                if s<167 then
                  9942+27*(s-165)
                else
                  9997+29*(s-167)
              else
                if s<171 then
                  10056+31*(s-169)
                else
                  if s<172 then
                    10119
                  else
                    10152+34*(s-172)
        else
          if s<191 then
            if s<182 then
              if s<178 then
                if s<176 then
                  10221+36*(s-174)
                else
                  10294+38*(s-176)
              else
                if s<180 then
                  10371+40*(s-178)
                else
                  10452+42*(s-180)
            else
              if s<186 then
                if s<184 then
                  10537+44*(s-182)
                else
                  10626+46*(s-184)
              else
                if s<188 then
                  10719+48*(s-186)
                else
                  if s<189 then
                    10816
                  else
                    10866+51*(s-189)
          else
            if s<200 then
              if s<195 then
                if s<193 then
                  10969+53*(s-191)
                else
                  11076+55*(s-193)
              else
                if s<197 then
                  11187+57*(s-195)
                else
                  if s<198 then
                    11302
                  else
                    11361+60*(s-198)
            else
              if s<204 then
                if s<202 then
                  11482+62*(s-200)
                else
                  11607+64*(s-202)
              else
                if s<206 then
                  11736+66*(s-204)
                else
                  if s<207 then
                    11869
                  else
                    11937+69*(s-207)
      else
        if s<244 then
          if s<226 then
            if s<217 then
              if s<213 then
                if s<211 then
                  12076+71*(s-209)
                else
                  12219+73*(s-211)
              else
                if s<215 then
                  12366+75*(s-213)
                else
                  12517+77*(s-215)
            else
              if s<221 then
                if s<219 then
                  12672+79*(s-217)
                else
                  12831+81*(s-219)
              else
                if s<223 then
                  12994+83*(s-221)
                else
                  if s<224 then
                    13161
                  else
                    13246+86*(s-224)
          else
            if s<235 then
              if s<230 then
                if s<228 then
                  13419+88*(s-226)
                else
                  13596+90*(s-228)
              else
                if s<232 then
                  13777+92*(s-230)
                else
                  if s<233 then
                    13962
                  else
                    14056+95*(s-233)
            else
              if s<239 then
                if s<237 then
                  14247+97*(s-235)
                else
                  14442+99*(s-237)
              else
                if s<241 then
                  14641+101*(s-239)
                else
                  if s<242 then
                    14844
                  else
                    14947+104*(s-242)
        else
          if s<261 then
            if s<252 then
              if s<248 then
                if s<246 then
                  15156+106*(s-244)
                else
                  15369+108*(s-246)
              else
                if s<250 then
                  15586+110*(s-248)
                else
                  15807+112*(s-250)
            else
              if s<256 then
                if s<254 then
                  16032+114*(s-252)
                else
                  16261+116*(s-254)
              else
                if s<258 then
                  16494+118*(s-256)
                else
                  if s<259 then
                    16731
                  else
                    16851+121*(s-259)
          else
            if s<270 then
              if s<265 then
                if s<263 then
                  17094+123*(s-261)
                else
                  17341+125*(s-263)
              else
                if s<267 then
                  17592+127*(s-265)
                else
                  if s<268 then
                    17847
                  else
                    17976+130*(s-268)
            else
              if s<274 then
                if s<272 then
                  18237+132*(s-270)
                else
                  18502+134*(s-272)
              else
                if s<276 then
                  18771+136*(s-274)
                else
                  if s<277 then
                    19044
                  else
                    19182+139*(s-277)
  else
    if s<418 then
      if s<348 then
        if s<313 then
          if s<296 then
            if s<287 then
              if s<283 then
                if s<281 then
                  19533+75*(s-279)
                else
                  19684+76*(s-281)
              else
                if s<285 then
                  19836+76*(s-283)
                else
                  19989+77*(s-285)
            else
              if s<291 then
                if s<289 then
                  20143+77*(s-287)
                else
                  20298+78*(s-289)
              else
                if s<293 then
                  20454+78*(s-291)
                else
                  20611+79*(s-293)
          else
            if s<304 then
              if s<300 then
                20848+80*(s-296)
              else
                21168+81*(s-300)
            else
              if s<308 then
                21492+82*(s-304)
              else
                21820+83*(s-308)
        else
          if s<330 then
            if s<321 then
              if s<317 then
                22236+84*(s-313)
              else
                22573+85*(s-317)
            else
              if s<325 then
                22914+86*(s-321)
              else
                if s<327 then
                  23259+87*(s-325)
                else
                  if s<328 then
                    23433
                  else
                    23520+88*(s-328)
          else
            if s<339 then
              if s<334 then
                if s<332 then
                  23696+88*(s-330)
                else
                  23872+89*(s-332)
              else
                if s<336 then
                  24050+89*(s-334)
                else
                  24228+90*(s-336)
            else
              if s<343 then
                if s<341 then
                  24498+90*(s-339)
                else
                  24679+91*(s-341)
              else
                if s<345 then
                  24861+91*(s-343)
                else
                  25044+92*(s-345)
      else
        if s<383 then
          if s<365 then
            if s<356 then
              if s<352 then
                25320+93*(s-348)
              else
                25692+94*(s-352)
            else
              if s<360 then
                26068+95*(s-356)
              else
                26448+96*(s-360)
          else
            if s<374 then
              if s<369 then
                26929+97*(s-365)
              else
                if s<371 then
                  27318+98*(s-369)
                else
                  if s<372 then
                    27514
                  else
                    27612+99*(s-372)
            else
              if s<378 then
                if s<376 then
                  27810+99*(s-374)
                else
                  28008+100*(s-376)
              else
                if s<380 then
                  28208+100*(s-378)
                else
                  28408+101*(s-380)
        else
          if s<400 then
            if s<391 then
              if s<387 then
                if s<385 then
                  28711+101*(s-383)
                else
                  28914+102*(s-385)
              else
                if s<389 then
                  29118+102*(s-387)
                else
                  29323+103*(s-389)
            else
              if s<395 then
                if s<393 then
                  29529+103*(s-391)
                else
                  29736+104*(s-393)
              else
                if s<397 then
                  29944+104*(s-395)
                else
                  30153+105*(s-397)
          else
            if s<409 then
              if s<404 then
                30468+106*(s-400)
              else
                30892+107*(s-404)
            else
              if s<413 then
                31428+108*(s-409)
              else
                if s<415 then
                  31861+109*(s-413)
                else
                  if s<416 then
                    32079
                  else
                    32188+110*(s-416)
    else
      if s<488 then
        if s<453 then
          if s<435 then
            if s<426 then
              if s<422 then
                if s<420 then
                  32408+110*(s-418)
                else
                  32628+111*(s-420)
              else
                if s<424 then
                  32850+111*(s-422)
                else
                  33072+112*(s-424)
            else
              if s<430 then
                if s<428 then
                  33296+112*(s-426)
                else
                  33520+113*(s-428)
              else
                if s<432 then
                  33746+113*(s-430)
                else
                  33972+114*(s-432)
          else
            if s<444 then
              if s<439 then
                if s<437 then
                  34314+114*(s-435)
                else
                  34543+115*(s-437)
              else
                if s<441 then
                  34773+115*(s-439)
                else
                  35004+116*(s-441)
            else
              if s<448 then
                35352+117*(s-444)
              else
                35820+118*(s-448)
        else
          if s<470 then
            if s<461 then
              if s<457 then
                36411+119*(s-453)
              else
                36888+120*(s-457)
            else
              if s<465 then
                37369+121*(s-461)
              else
                if s<467 then
                  37854+122*(s-465)
                else
                  if s<468 then
                    38098
                  else
                    38220+123*(s-468)
          else
            if s<479 then
              if s<474 then
                if s<472 then
                  38466+123*(s-470)
                else
                  38712+124*(s-472)
              else
                if s<476 then
                  38960+124*(s-474)
                else
                  39208+125*(s-476)
            else
              if s<483 then
                if s<481 then
                  39583+125*(s-479)
                else
                  39834+126*(s-481)
              else
                if s<485 then
                  40086+126*(s-483)
                else
                  40339+127*(s-485)
      else
        if s<523 then
          if s<505 then
            if s<496 then
              if s<492 then
                40720+128*(s-488)
              else
                41232+129*(s-492)
            else
              if s<500 then
                41748+130*(s-496)
              else
                42268+131*(s-500)
          else
            if s<514 then
              if s<509 then
                42924+132*(s-505)
              else
                if s<511 then
                  43453+133*(s-509)
                else
                  if s<512 then
                    43719
                  else
                    43852+134*(s-512)
            else
              if s<518 then
                if s<516 then
                  44120+134*(s-514)
                else
                  44388+135*(s-516)
              else
                if s<520 then
                  44658+135*(s-518)
                else
                  44928+136*(s-520)
        else
          if s<540 then
            if s<531 then
              if s<527 then
                if s<525 then
                  45336+136*(s-523)
                else
                  45609+137*(s-525)
              else
                if s<529 then
                  45883+137*(s-527)
                else
                  46158+138*(s-529)
            else
              if s<535 then
                if s<533 then
                  46434+138*(s-531)
                else
                  46715+149*(s-533)
              else
                if s<537 then
                  47013+149*(s-535)
                else
                  47312+150*(s-537)
          else
            if s<549 then
              if s<544 then
                if s<542 then
                  47763+150*(s-540)
                else
                  48064+151*(s-542)
              else
                if s<546 then
                  48367+151*(s-544)
                else
                  48670+152*(s-546)
            else
              if s<553 then
                49127+153*(s-549)
              else
                49739+154*(s-553)

private theorem slice_0 :
    FiniteBooleanRows.slice 558 32 (row 70 values) 0=true := by decide +kernel

private theorem slice_1 :
    FiniteBooleanRows.slice 558 32 (row 70 values) 1=true := by decide +kernel

private theorem slice_2 :
    FiniteBooleanRows.slice 558 32 (row 70 values) 2=true := by decide +kernel

private theorem slice_3 :
    FiniteBooleanRows.slice 558 32 (row 70 values) 3=true := by decide +kernel

private theorem slice_4 :
    FiniteBooleanRows.slice 558 32 (row 70 values) 4=true := by decide +kernel

private theorem slice_5 :
    FiniteBooleanRows.slice 558 32 (row 70 values) 5=true := by decide +kernel

private theorem slice_6 :
    FiniteBooleanRows.slice 558 32 (row 70 values) 6=true := by decide +kernel

private theorem slice_7 :
    FiniteBooleanRows.slice 558 32 (row 70 values) 7=true := by decide +kernel

private theorem slice_8 :
    FiniteBooleanRows.slice 558 32 (row 70 values) 8=true := by decide +kernel

private theorem slice_9 :
    FiniteBooleanRows.slice 558 32 (row 70 values) 9=true := by decide +kernel

private theorem slice_10 :
    FiniteBooleanRows.slice 558 32 (row 70 values) 10=true := by decide +kernel

private theorem slice_11 :
    FiniteBooleanRows.slice 558 32 (row 70 values) 11=true := by decide +kernel

private theorem slice_12 :
    FiniteBooleanRows.slice 558 32 (row 70 values) 12=true := by decide +kernel

private theorem slice_13 :
    FiniteBooleanRows.slice 558 32 (row 70 values) 13=true := by decide +kernel

private theorem slice_14 :
    FiniteBooleanRows.slice 558 32 (row 70 values) 14=true := by decide +kernel

private theorem slice_15 :
    FiniteBooleanRows.slice 558 32 (row 70 values) 15=true := by decide +kernel

private theorem slice_16 :
    FiniteBooleanRows.slice 558 32 (row 70 values) 16=true := by decide +kernel

private theorem slice_17 :
    FiniteBooleanRows.slice 558 32 (row 70 values) 17=true := by decide +kernel

private theorem rows : (List.range (order 70+1)).all (row 70 values)=true := by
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

theorem profile : Nonempty (Profile 70) :=
  profile_from_rows 70 values rows (by decide +kernel)

#print axioms profile

end Erdos556External.Even47ProfileData70
