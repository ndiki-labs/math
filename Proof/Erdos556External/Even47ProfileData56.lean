module
import all Erdos556External.Even47ProfileWitness
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini. Private profile certificate for the half-length 56. -/
namespace Erdos556External.Even47ProfileData56

open Erdos556External.Even47Numerics
open Erdos556External.Even47ProfileWitness
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def values (s : Nat) : Nat :=
  if s<223 then
    if s<111 then
      if s<55 then
        if s<27 then
          if s<13 then
            if s<6 then
              if s<3 then
                if s<1 then
                  0
                else
                  0+1*(s-1)
              else
                if s<4 then
                  3
                else
                  6+4*(s-4)
            else
              if s<9 then
                if s<7 then
                  15
                else
                  21+7*(s-7)
              else
                if s<11 then
                  36+9*(s-9)
                else
                  55+11*(s-11)
          else
            if s<20 then
              if s<16 then
                if s<14 then
                  78
                else
                  91+14*(s-14)
              else
                if s<18 then
                  120+16*(s-16)
                else
                  153+18*(s-18)
            else
              if s<23 then
                if s<21 then
                  190
                else
                  210+21*(s-21)
              else
                if s<25 then
                  253+23*(s-23)
                else
                  300+25*(s-25)
        else
          if s<41 then
            if s<34 then
              if s<30 then
                if s<28 then
                  351
                else
                  378+28*(s-28)
              else
                if s<32 then
                  435+30*(s-30)
                else
                  496+32*(s-32)
            else
              if s<37 then
                if s<35 then
                  561
                else
                  595+35*(s-35)
              else
                if s<39 then
                  666+37*(s-37)
                else
                  741+39*(s-39)
          else
            if s<48 then
              if s<44 then
                if s<42 then
                  820
                else
                  861+42*(s-42)
              else
                if s<46 then
                  946+44*(s-44)
                else
                  1035+46*(s-46)
            else
              if s<51 then
                if s<49 then
                  1128
                else
                  1176+49*(s-49)
              else
                if s<53 then
                  1275+51*(s-51)
                else
                  1378+53*(s-53)
      else
        if s<83 then
          if s<69 then
            if s<62 then
              if s<58 then
                if s<56 then
                  1485
                else
                  1540+56*(s-56)
              else
                if s<60 then
                  1653+58*(s-58)
                else
                  1770+60*(s-60)
            else
              if s<65 then
                if s<63 then
                  1891
                else
                  1953+63*(s-63)
              else
                if s<67 then
                  2080+65*(s-65)
                else
                  2211+67*(s-67)
          else
            if s<76 then
              if s<72 then
                if s<70 then
                  2346
                else
                  2415+70*(s-70)
              else
                if s<74 then
                  2556+72*(s-72)
                else
                  2701+74*(s-74)
            else
              if s<79 then
                if s<77 then
                  2850
                else
                  2926+77*(s-77)
              else
                if s<81 then
                  3081+79*(s-79)
                else
                  3240+81*(s-81)
        else
          if s<97 then
            if s<90 then
              if s<86 then
                if s<84 then
                  3403
                else
                  3486+84*(s-84)
              else
                if s<88 then
                  3655+86*(s-86)
                else
                  3828+88*(s-88)
            else
              if s<93 then
                if s<91 then
                  4005
                else
                  4095+91*(s-91)
              else
                if s<95 then
                  4278+93*(s-93)
                else
                  4465+95*(s-95)
          else
            if s<104 then
              if s<100 then
                if s<98 then
                  4656
                else
                  4753+98*(s-98)
              else
                if s<102 then
                  4950+100*(s-100)
                else
                  5151+102*(s-102)
            else
              if s<107 then
                if s<105 then
                  5356
                else
                  5460+105*(s-105)
              else
                if s<109 then
                  5671+107*(s-107)
                else
                  5886+109*(s-109)
    else
      if s<167 then
        if s<139 then
          if s<125 then
            if s<118 then
              if s<114 then
                if s<112 then
                  6105
                else
                  6106+2*(s-112)
              else
                if s<116 then
                  6111+4*(s-114)
                else
                  6120+6*(s-116)
            else
              if s<121 then
                if s<119 then
                  6133
                else
                  6141+9*(s-119)
              else
                if s<123 then
                  6160+11*(s-121)
                else
                  6183+13*(s-123)
          else
            if s<132 then
              if s<128 then
                if s<126 then
                  6210
                else
                  6225+16*(s-126)
              else
                if s<130 then
                  6258+18*(s-128)
                else
                  6295+20*(s-130)
            else
              if s<135 then
                if s<133 then
                  6336
                else
                  6358+23*(s-133)
              else
                if s<137 then
                  6405+25*(s-135)
                else
                  6456+27*(s-137)
        else
          if s<153 then
            if s<146 then
              if s<142 then
                if s<140 then
                  6511
                else
                  6540+30*(s-140)
              else
                if s<144 then
                  6601+32*(s-142)
                else
                  6666+34*(s-144)
            else
              if s<149 then
                if s<147 then
                  6735
                else
                  6771+37*(s-147)
              else
                if s<151 then
                  6846+39*(s-149)
                else
                  6925+41*(s-151)
          else
            if s<160 then
              if s<156 then
                if s<154 then
                  7008
                else
                  7051+44*(s-154)
              else
                if s<158 then
                  7140+46*(s-156)
                else
                  7233+48*(s-158)
            else
              if s<163 then
                if s<161 then
                  7330
                else
                  7380+51*(s-161)
              else
                if s<165 then
                  7483+53*(s-163)
                else
                  7590+55*(s-165)
      else
        if s<195 then
          if s<181 then
            if s<174 then
              if s<170 then
                if s<168 then
                  7701
                else
                  7758+58*(s-168)
              else
                if s<172 then
                  7875+60*(s-170)
                else
                  7996+62*(s-172)
            else
              if s<177 then
                if s<175 then
                  8121
                else
                  8185+65*(s-175)
              else
                if s<179 then
                  8316+67*(s-177)
                else
                  8451+69*(s-179)
          else
            if s<188 then
              if s<184 then
                if s<182 then
                  8590
                else
                  8661+72*(s-182)
              else
                if s<186 then
                  8806+74*(s-184)
                else
                  8955+76*(s-186)
            else
              if s<191 then
                if s<189 then
                  9108
                else
                  9186+79*(s-189)
              else
                if s<193 then
                  9345+81*(s-191)
                else
                  9508+83*(s-193)
        else
          if s<209 then
            if s<202 then
              if s<198 then
                if s<196 then
                  9675
                else
                  9760+86*(s-196)
              else
                if s<200 then
                  9933+88*(s-198)
                else
                  10110+90*(s-200)
            else
              if s<205 then
                if s<203 then
                  10291
                else
                  10383+93*(s-203)
              else
                if s<207 then
                  10570+95*(s-205)
                else
                  10761+97*(s-207)
          else
            if s<216 then
              if s<212 then
                if s<210 then
                  10956
                else
                  11055+100*(s-210)
              else
                if s<214 then
                  11256+102*(s-212)
                else
                  11461+104*(s-214)
            else
              if s<219 then
                if s<217 then
                  11670
                else
                  11776+107*(s-217)
              else
                if s<221 then
                  11991+109*(s-219)
                else
                  12210+111*(s-221)
  else
    if s<334 then
      if s<278 then
        if s<250 then
          if s<236 then
            if s<229 then
              if s<226 then
                if s<224 then
                  12561
                else
                  12622+62*(s-224)
              else
                12746+62*(s-226)
            else
              if s<232 then
                12933+63*(s-229)
              else
                13122+64*(s-232)
          else
            if s<243 then
              if s<239 then
                13378+65*(s-236)
              else
                if s<241 then
                  13573+65*(s-239)
                else
                  13704+66*(s-241)
            else
              if s<246 then
                if s<244 then
                  13836
                else
                  13902+67*(s-244)
              else
                if s<248 then
                  14036+67*(s-246)
                else
                  14170+68*(s-248)
        else
          if s<264 then
            if s<257 then
              if s<253 then
                14306+68*(s-250)
              else
                14511+69*(s-253)
            else
              if s<260 then
                14788+70*(s-257)
              else
                14998+71*(s-260)
          else
            if s<271 then
              if s<267 then
                15282+72*(s-264)
              else
                if s<269 then
                  15498+72*(s-267)
                else
                  15643+73*(s-269)
            else
              if s<274 then
                if s<272 then
                  15789
                else
                  15862+74*(s-272)
              else
                if s<276 then
                  16010+74*(s-274)
                else
                  16158+75*(s-276)
      else
        if s<306 then
          if s<292 then
            if s<285 then
              if s<281 then
                16308+75*(s-278)
              else
                16534+76*(s-281)
            else
              if s<288 then
                16839+77*(s-285)
              else
                17070+78*(s-288)
          else
            if s<299 then
              if s<295 then
                17382+79*(s-292)
              else
                if s<297 then
                  17619+79*(s-295)
                else
                  17778+80*(s-297)
            else
              if s<302 then
                if s<300 then
                  17938
                else
                  18018+81*(s-300)
              else
                if s<304 then
                  18180+81*(s-302)
                else
                  18342+82*(s-304)
        else
          if s<320 then
            if s<313 then
              if s<309 then
                18506+82*(s-306)
              else
                18753+83*(s-309)
            else
              if s<316 then
                19086+84*(s-313)
              else
                19338+85*(s-316)
          else
            if s<327 then
              if s<323 then
                19678+86*(s-320)
              else
                if s<325 then
                  19936+86*(s-323)
                else
                  20109+87*(s-325)
            else
              if s<330 then
                if s<328 then
                  20283
                else
                  20370+88*(s-328)
              else
                if s<332 then
                  20546+88*(s-330)
                else
                  20722+89*(s-332)
    else
      if s<390 then
        if s<362 then
          if s<348 then
            if s<341 then
              if s<337 then
                20900+89*(s-334)
              else
                21168+90*(s-337)
            else
              if s<344 then
                21529+91*(s-341)
              else
                21802+92*(s-344)
          else
            if s<355 then
              if s<351 then
                22170+93*(s-348)
              else
                if s<353 then
                  22449+93*(s-351)
                else
                  22636+94*(s-353)
            else
              if s<358 then
                if s<356 then
                  22824
                else
                  22918+95*(s-356)
              else
                if s<360 then
                  23108+95*(s-358)
                else
                  23298+96*(s-360)
        else
          if s<376 then
            if s<369 then
              if s<365 then
                23490+96*(s-362)
              else
                23779+97*(s-365)
            else
              if s<372 then
                24168+98*(s-369)
              else
                24462+99*(s-372)
          else
            if s<383 then
              if s<379 then
                24858+100*(s-376)
              else
                if s<381 then
                  25158+100*(s-379)
                else
                  25359+101*(s-381)
            else
              if s<386 then
                if s<384 then
                  25561
                else
                  25662+102*(s-384)
              else
                if s<388 then
                  25866+102*(s-386)
                else
                  26070+103*(s-388)
      else
        if s<418 then
          if s<404 then
            if s<397 then
              if s<393 then
                26276+103*(s-390)
              else
                26586+104*(s-393)
            else
              if s<400 then
                27003+105*(s-397)
              else
                27318+106*(s-400)
          else
            if s<411 then
              if s<407 then
                27742+107*(s-404)
              else
                if s<409 then
                  28063+107*(s-407)
                else
                  28278+108*(s-409)
            else
              if s<414 then
                if s<412 then
                  28494
                else
                  28602+109*(s-412)
              else
                if s<416 then
                  28820+109*(s-414)
                else
                  29038+110*(s-416)
        else
          if s<432 then
            if s<425 then
              if s<421 then
                29258+110*(s-418)
              else
                29589+111*(s-421)
            else
              if s<428 then
                30034+112*(s-425)
              else
                30370+113*(s-428)
          else
            if s<439 then
              if s<435 then
                30822+114*(s-432)
              else
                if s<437 then
                  31164+114*(s-435)
                else
                  31393+115*(s-437)
            else
              if s<442 then
                if s<440 then
                  31623
                else
                  31738+116*(s-440)
              else
                if s<444 then
                  31970+116*(s-442)
                else
                  32202+117*(s-444)

private theorem slice_0 :
    FiniteBooleanRows.slice 446 32 (row 56 values) 0=true := by decide +kernel

private theorem slice_1 :
    FiniteBooleanRows.slice 446 32 (row 56 values) 1=true := by decide +kernel

private theorem slice_2 :
    FiniteBooleanRows.slice 446 32 (row 56 values) 2=true := by decide +kernel

private theorem slice_3 :
    FiniteBooleanRows.slice 446 32 (row 56 values) 3=true := by decide +kernel

private theorem slice_4 :
    FiniteBooleanRows.slice 446 32 (row 56 values) 4=true := by decide +kernel

private theorem slice_5 :
    FiniteBooleanRows.slice 446 32 (row 56 values) 5=true := by decide +kernel

private theorem slice_6 :
    FiniteBooleanRows.slice 446 32 (row 56 values) 6=true := by decide +kernel

private theorem slice_7 :
    FiniteBooleanRows.slice 446 32 (row 56 values) 7=true := by decide +kernel

private theorem slice_8 :
    FiniteBooleanRows.slice 446 32 (row 56 values) 8=true := by decide +kernel

private theorem slice_9 :
    FiniteBooleanRows.slice 446 32 (row 56 values) 9=true := by decide +kernel

private theorem slice_10 :
    FiniteBooleanRows.slice 446 32 (row 56 values) 10=true := by decide +kernel

private theorem slice_11 :
    FiniteBooleanRows.slice 446 32 (row 56 values) 11=true := by decide +kernel

private theorem slice_12 :
    FiniteBooleanRows.slice 446 32 (row 56 values) 12=true := by decide +kernel

private theorem slice_13 :
    FiniteBooleanRows.slice 446 32 (row 56 values) 13=true := by decide +kernel

private theorem rows : (List.range (order 56+1)).all (row 56 values)=true := by
  apply FiniteBooleanRows.of_slices (width := 32) (by decide)
  intro i within
  change i<14 at within
  have possible : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 := by omega
  rcases possible with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

theorem profile : Nonempty (Profile 56) :=
  profile_from_rows 56 values rows (by decide +kernel)

#print axioms profile

end Erdos556External.Even47ProfileData56
