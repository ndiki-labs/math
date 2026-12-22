module
import all Erdos556External.Even47ProfileWitness
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini. Private profile certificate for the half-length 59. -/
namespace Erdos556External.Even47ProfileData59

open Erdos556External.Even47Numerics
open Erdos556External.Even47ProfileWitness
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def values (s : Nat) : Nat :=
  if s<235 then
    if s<117 then
      if s<58 then
        if s<29 then
          if s<14 then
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
              if s<10 then
                if s<8 then
                  21
                else
                  28+8*(s-8)
              else
                if s<12 then
                  45+10*(s-10)
                else
                  66+12*(s-12)
          else
            if s<21 then
              if s<17 then
                if s<15 then
                  91
                else
                  105+15*(s-15)
              else
                if s<19 then
                  136+17*(s-17)
                else
                  171+19*(s-19)
            else
              if s<25 then
                if s<23 then
                  210+21*(s-21)
                else
                  253+23*(s-23)
              else
                if s<27 then
                  300+25*(s-25)
                else
                  351+27*(s-27)
        else
          if s<43 then
            if s<36 then
              if s<32 then
                if s<30 then
                  406
                else
                  435+30*(s-30)
              else
                if s<34 then
                  496+32*(s-32)
                else
                  561+34*(s-34)
            else
              if s<39 then
                if s<37 then
                  630
                else
                  666+37*(s-37)
              else
                if s<41 then
                  741+39*(s-39)
                else
                  820+41*(s-41)
          else
            if s<50 then
              if s<46 then
                if s<44 then
                  903
                else
                  946+44*(s-44)
              else
                if s<48 then
                  1035+46*(s-46)
                else
                  1128+48*(s-48)
            else
              if s<54 then
                if s<52 then
                  1225+50*(s-50)
                else
                  1326+52*(s-52)
              else
                if s<56 then
                  1431+54*(s-54)
                else
                  1540+56*(s-56)
      else
        if s<87 then
          if s<72 then
            if s<65 then
              if s<61 then
                if s<59 then
                  1653
                else
                  1711+59*(s-59)
              else
                if s<63 then
                  1830+61*(s-61)
                else
                  1953+63*(s-63)
            else
              if s<68 then
                if s<66 then
                  2080
                else
                  2145+66*(s-66)
              else
                if s<70 then
                  2278+68*(s-68)
                else
                  2415+70*(s-70)
          else
            if s<79 then
              if s<75 then
                if s<73 then
                  2556
                else
                  2628+73*(s-73)
              else
                if s<77 then
                  2775+75*(s-75)
                else
                  2926+77*(s-77)
            else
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
          if s<102 then
            if s<94 then
              if s<90 then
                if s<88 then
                  3741
                else
                  3828+88*(s-88)
              else
                if s<92 then
                  4005+90*(s-90)
                else
                  4186+92*(s-92)
            else
              if s<98 then
                if s<96 then
                  4371+94*(s-94)
                else
                  4560+96*(s-96)
              else
                if s<100 then
                  4753+98*(s-98)
                else
                  4950+100*(s-100)
          else
            if s<109 then
              if s<105 then
                if s<103 then
                  5151
                else
                  5253+103*(s-103)
              else
                if s<107 then
                  5460+105*(s-105)
                else
                  5671+107*(s-107)
            else
              if s<113 then
                if s<111 then
                  5886+109*(s-109)
                else
                  6105+111*(s-111)
              else
                if s<115 then
                  6328+113*(s-113)
                else
                  6555+115*(s-115)
    else
      if s<176 then
        if s<146 then
          if s<131 then
            if s<124 then
              if s<120 then
                if s<118 then
                  6786
                else
                  6787+2*(s-118)
              else
                if s<122 then
                  6792+4*(s-120)
                else
                  6801+6*(s-122)
            else
              if s<127 then
                if s<125 then
                  6814
                else
                  6822+9*(s-125)
              else
                if s<129 then
                  6841+11*(s-127)
                else
                  6864+13*(s-129)
          else
            if s<138 then
              if s<134 then
                if s<132 then
                  6891
                else
                  6906+16*(s-132)
              else
                if s<136 then
                  6939+18*(s-134)
                else
                  6976+20*(s-136)
            else
              if s<142 then
                if s<140 then
                  7017+22*(s-138)
                else
                  7062+24*(s-140)
              else
                if s<144 then
                  7111+26*(s-142)
                else
                  7164+28*(s-144)
        else
          if s<161 then
            if s<153 then
              if s<149 then
                if s<147 then
                  7221
                else
                  7251+31*(s-147)
              else
                if s<151 then
                  7314+33*(s-149)
                else
                  7381+35*(s-151)
            else
              if s<157 then
                if s<155 then
                  7452+37*(s-153)
                else
                  7527+39*(s-155)
              else
                if s<159 then
                  7606+41*(s-157)
                else
                  7689+43*(s-159)
          else
            if s<168 then
              if s<164 then
                if s<162 then
                  7776
                else
                  7821+46*(s-162)
              else
                if s<166 then
                  7914+48*(s-164)
                else
                  8011+50*(s-166)
            else
              if s<172 then
                if s<170 then
                  8112+52*(s-168)
                else
                  8217+54*(s-170)
              else
                if s<174 then
                  8326+56*(s-172)
                else
                  8439+58*(s-174)
      else
        if s<205 then
          if s<190 then
            if s<183 then
              if s<179 then
                if s<177 then
                  8556
                else
                  8616+61*(s-177)
              else
                if s<181 then
                  8739+63*(s-179)
                else
                  8866+65*(s-181)
            else
              if s<186 then
                if s<184 then
                  8997
                else
                  9064+68*(s-184)
              else
                if s<188 then
                  9201+70*(s-186)
                else
                  9342+72*(s-188)
          else
            if s<197 then
              if s<193 then
                if s<191 then
                  9487
                else
                  9561+75*(s-191)
              else
                if s<195 then
                  9712+77*(s-193)
                else
                  9867+79*(s-195)
            else
              if s<201 then
                if s<199 then
                  10026+81*(s-197)
                else
                  10189+83*(s-199)
              else
                if s<203 then
                  10356+85*(s-201)
                else
                  10527+87*(s-203)
        else
          if s<220 then
            if s<212 then
              if s<208 then
                if s<206 then
                  10702
                else
                  10791+90*(s-206)
              else
                if s<210 then
                  10972+92*(s-208)
                else
                  11157+94*(s-210)
            else
              if s<216 then
                if s<214 then
                  11346+96*(s-212)
                else
                  11539+98*(s-214)
              else
                if s<218 then
                  11736+100*(s-216)
                else
                  11937+102*(s-218)
          else
            if s<227 then
              if s<223 then
                if s<221 then
                  12142
                else
                  12246+105*(s-221)
              else
                if s<225 then
                  12457+107*(s-223)
                else
                  12672+109*(s-225)
            else
              if s<231 then
                if s<229 then
                  12891+111*(s-227)
                else
                  13114+113*(s-229)
              else
                if s<233 then
                  13341+115*(s-231)
                else
                  13572+117*(s-233)
  else
    if s<352 then
      if s<293 then
        if s<264 then
          if s<249 then
            if s<242 then
              if s<238 then
                if s<236 then
                  13923
                else
                  13987+65*(s-236)
              else
                if s<240 then
                  14117+65*(s-238)
                else
                  14247+66*(s-240)
            else
              if s<245 then
                14379+66*(s-242)
              else
                14578+67*(s-245)
          else
            if s<256 then
              if s<252 then
                14847+68*(s-249)
              else
                15051+69*(s-252)
            else
              if s<260 then
                15327+70*(s-256)
              else
                15607+71*(s-260)
        else
          if s<278 then
            if s<271 then
              if s<267 then
                15891+72*(s-264)
              else
                if s<269 then
                  16107+72*(s-267)
                else
                  16252+73*(s-269)
            else
              if s<274 then
                if s<272 then
                  16398
                else
                  16471+74*(s-272)
              else
                if s<276 then
                  16619+74*(s-274)
                else
                  16767+75*(s-276)
          else
            if s<285 then
              if s<281 then
                16917+75*(s-278)
              else
                17143+76*(s-281)
            else
              if s<289 then
                17448+77*(s-285)
              else
                17757+78*(s-289)
      else
        if s<322 then
          if s<307 then
            if s<300 then
              if s<296 then
                18070+79*(s-293)
              else
                18307+80*(s-296)
            else
              if s<303 then
                18627+81*(s-300)
              else
                if s<305 then
                  18870+81*(s-303)
                else
                  19033+82*(s-305)
          else
            if s<314 then
              if s<310 then
                if s<308 then
                  19197
                else
                  19279+83*(s-308)
              else
                if s<312 then
                  19445+83*(s-310)
                else
                  19611+84*(s-312)
            else
              if s<318 then
                if s<316 then
                  19779+84*(s-314)
                else
                  19947+85*(s-316)
              else
                if s<320 then
                  20117+85*(s-318)
                else
                  20287+86*(s-320)
        else
          if s<337 then
            if s<329 then
              if s<325 then
                20459+86*(s-322)
              else
                20718+87*(s-325)
            else
              if s<333 then
                21067+88*(s-329)
              else
                21420+89*(s-333)
          else
            if s<344 then
              if s<340 then
                21777+90*(s-337)
              else
                22047+91*(s-340)
            else
              if s<348 then
                22411+92*(s-344)
              else
                22779+93*(s-348)
    else
      if s<411 then
        if s<381 then
          if s<366 then
            if s<359 then
              if s<355 then
                23151+94*(s-352)
              else
                if s<357 then
                  23433+94*(s-355)
                else
                  23622+95*(s-357)
            else
              if s<362 then
                if s<360 then
                  23812
                else
                  23907+96*(s-360)
              else
                if s<364 then
                  24099+96*(s-362)
                else
                  24291+97*(s-364)
          else
            if s<373 then
              if s<369 then
                24485+97*(s-366)
              else
                24777+98*(s-369)
            else
              if s<377 then
                25170+99*(s-373)
              else
                25567+100*(s-377)
        else
          if s<396 then
            if s<388 then
              if s<384 then
                25968+101*(s-381)
              else
                26271+102*(s-384)
            else
              if s<392 then
                26679+103*(s-388)
              else
                27091+104*(s-392)
          else
            if s<403 then
              if s<399 then
                27507+105*(s-396)
              else
                if s<401 then
                  27822+105*(s-399)
                else
                  28033+106*(s-401)
            else
              if s<407 then
                if s<405 then
                  28245+106*(s-403)
                else
                  28458+107*(s-405)
              else
                if s<409 then
                  28672+107*(s-407)
                else
                  28887+108*(s-409)
      else
        if s<440 then
          if s<425 then
            if s<418 then
              if s<414 then
                if s<412 then
                  29103
                else
                  29211+109*(s-412)
              else
                if s<416 then
                  29429+109*(s-414)
                else
                  29647+110*(s-416)
            else
              if s<421 then
                29867+110*(s-418)
              else
                30198+111*(s-421)
          else
            if s<432 then
              if s<428 then
                30643+112*(s-425)
              else
                30979+113*(s-428)
            else
              if s<436 then
                31431+114*(s-432)
              else
                31887+115*(s-436)
        else
          if s<455 then
            if s<447 then
              if s<443 then
                32347+116*(s-440)
              else
                if s<445 then
                  32695+116*(s-443)
                else
                  32928+117*(s-445)
            else
              if s<451 then
                if s<449 then
                  33162+117*(s-447)
                else
                  33397+118*(s-449)
              else
                if s<453 then
                  33633+118*(s-451)
                else
                  33870+119*(s-453)
          else
            if s<462 then
              if s<458 then
                if s<456 then
                  34108
                else
                  34227+120*(s-456)
              else
                if s<460 then
                  34467+120*(s-458)
                else
                  34707+121*(s-460)
            else
              if s<466 then
                if s<464 then
                  34949+121*(s-462)
                else
                  35191+122*(s-464)
              else
                if s<468 then
                  35435+122*(s-466)
                else
                  35679+123*(s-468)

private theorem slice_0 :
    FiniteBooleanRows.slice 470 32 (row 59 values) 0=true := by decide +kernel

private theorem slice_1 :
    FiniteBooleanRows.slice 470 32 (row 59 values) 1=true := by decide +kernel

private theorem slice_2 :
    FiniteBooleanRows.slice 470 32 (row 59 values) 2=true := by decide +kernel

private theorem slice_3 :
    FiniteBooleanRows.slice 470 32 (row 59 values) 3=true := by decide +kernel

private theorem slice_4 :
    FiniteBooleanRows.slice 470 32 (row 59 values) 4=true := by decide +kernel

private theorem slice_5 :
    FiniteBooleanRows.slice 470 32 (row 59 values) 5=true := by decide +kernel

private theorem slice_6 :
    FiniteBooleanRows.slice 470 32 (row 59 values) 6=true := by decide +kernel

private theorem slice_7 :
    FiniteBooleanRows.slice 470 32 (row 59 values) 7=true := by decide +kernel

private theorem slice_8 :
    FiniteBooleanRows.slice 470 32 (row 59 values) 8=true := by decide +kernel

private theorem slice_9 :
    FiniteBooleanRows.slice 470 32 (row 59 values) 9=true := by decide +kernel

private theorem slice_10 :
    FiniteBooleanRows.slice 470 32 (row 59 values) 10=true := by decide +kernel

private theorem slice_11 :
    FiniteBooleanRows.slice 470 32 (row 59 values) 11=true := by decide +kernel

private theorem slice_12 :
    FiniteBooleanRows.slice 470 32 (row 59 values) 12=true := by decide +kernel

private theorem slice_13 :
    FiniteBooleanRows.slice 470 32 (row 59 values) 13=true := by decide +kernel

private theorem slice_14 :
    FiniteBooleanRows.slice 470 32 (row 59 values) 14=true := by decide +kernel

private theorem rows : (List.range (order 59+1)).all (row 59 values)=true := by
  apply FiniteBooleanRows.of_slices (width := 32) (by decide)
  intro i within
  change i<15 at within
  have possible : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 := by omega
  rcases possible with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

theorem profile : Nonempty (Profile 59) :=
  profile_from_rows 59 values rows (by decide +kernel)

#print axioms profile

end Erdos556External.Even47ProfileData59
