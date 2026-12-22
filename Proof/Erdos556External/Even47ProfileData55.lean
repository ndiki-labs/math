module
import all Erdos556External.Even47ProfileWitness
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini. Private profile certificate for the half-length 55. -/
namespace Erdos556External.Even47ProfileData55

open Erdos556External.Even47Numerics
open Erdos556External.Even47ProfileWitness
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def values (s : Nat) : Nat :=
  if s<219 then
    if s<109 then
      if s<54 then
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
          if s<40 then
            if s<33 then
              if s<30 then
                if s<28 then
                  351
                else
                  378+28*(s-28)
              else
                if s<31 then
                  435
                else
                  465+31*(s-31)
            else
              if s<36 then
                if s<34 then
                  528
                else
                  561+34*(s-34)
              else
                if s<38 then
                  630+36*(s-36)
                else
                  703+38*(s-38)
          else
            if s<47 then
              if s<43 then
                if s<41 then
                  780
                else
                  820+41*(s-41)
              else
                if s<45 then
                  903+43*(s-43)
                else
                  990+45*(s-45)
            else
              if s<50 then
                if s<48 then
                  1081
                else
                  1128+48*(s-48)
              else
                if s<52 then
                  1225+50*(s-50)
                else
                  1326+52*(s-52)
      else
        if s<81 then
          if s<67 then
            if s<60 then
              if s<57 then
                if s<55 then
                  1431
                else
                  1485+55*(s-55)
              else
                if s<58 then
                  1596
                else
                  1653+58*(s-58)
            else
              if s<63 then
                if s<61 then
                  1770
                else
                  1830+61*(s-61)
              else
                if s<65 then
                  1953+63*(s-63)
                else
                  2080+65*(s-65)
          else
            if s<74 then
              if s<70 then
                if s<68 then
                  2211
                else
                  2278+68*(s-68)
              else
                if s<72 then
                  2415+70*(s-70)
                else
                  2556+72*(s-72)
            else
              if s<77 then
                if s<75 then
                  2701
                else
                  2775+75*(s-75)
              else
                if s<79 then
                  2926+77*(s-77)
                else
                  3081+79*(s-79)
        else
          if s<95 then
            if s<88 then
              if s<84 then
                if s<82 then
                  3240
                else
                  3321+82*(s-82)
              else
                if s<86 then
                  3486+84*(s-84)
                else
                  3655+86*(s-86)
            else
              if s<91 then
                if s<89 then
                  3828
                else
                  3916+89*(s-89)
              else
                if s<93 then
                  4095+91*(s-91)
                else
                  4278+93*(s-93)
          else
            if s<102 then
              if s<98 then
                if s<96 then
                  4465
                else
                  4560+96*(s-96)
              else
                if s<100 then
                  4753+98*(s-98)
                else
                  4950+100*(s-100)
            else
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
      if s<164 then
        if s<136 then
          if s<122 then
            if s<115 then
              if s<112 then
                if s<110 then
                  5886
                else
                  5887+2*(s-110)
              else
                if s<113 then
                  5892
                else
                  5896+5*(s-113)
            else
              if s<118 then
                if s<116 then
                  5907
                else
                  5914+8*(s-116)
              else
                if s<120 then
                  5931+10*(s-118)
                else
                  5952+12*(s-120)
          else
            if s<129 then
              if s<125 then
                if s<123 then
                  5977
                else
                  5991+15*(s-123)
              else
                if s<127 then
                  6022+17*(s-125)
                else
                  6057+19*(s-127)
            else
              if s<132 then
                if s<130 then
                  6096
                else
                  6117+22*(s-130)
              else
                if s<134 then
                  6162+24*(s-132)
                else
                  6211+26*(s-134)
        else
          if s<150 then
            if s<143 then
              if s<139 then
                if s<137 then
                  6264
                else
                  6292+29*(s-137)
              else
                if s<141 then
                  6351+31*(s-139)
                else
                  6414+33*(s-141)
            else
              if s<146 then
                if s<144 then
                  6481
                else
                  6516+36*(s-144)
              else
                if s<148 then
                  6589+38*(s-146)
                else
                  6666+40*(s-148)
          else
            if s<157 then
              if s<153 then
                if s<151 then
                  6747
                else
                  6789+43*(s-151)
              else
                if s<155 then
                  6876+45*(s-153)
                else
                  6967+47*(s-155)
            else
              if s<160 then
                if s<158 then
                  7062
                else
                  7111+50*(s-158)
              else
                if s<162 then
                  7212+52*(s-160)
                else
                  7317+54*(s-162)
      else
        if s<191 then
          if s<177 then
            if s<170 then
              if s<167 then
                if s<165 then
                  7426
                else
                  7482+57*(s-165)
              else
                if s<168 then
                  7597
                else
                  7656+60*(s-168)
            else
              if s<173 then
                if s<171 then
                  7777
                else
                  7839+63*(s-171)
              else
                if s<175 then
                  7966+65*(s-173)
                else
                  8097+67*(s-175)
          else
            if s<184 then
              if s<180 then
                if s<178 then
                  8232
                else
                  8301+70*(s-178)
              else
                if s<182 then
                  8442+72*(s-180)
                else
                  8587+74*(s-182)
            else
              if s<187 then
                if s<185 then
                  8736
                else
                  8812+77*(s-185)
              else
                if s<189 then
                  8967+79*(s-187)
                else
                  9126+81*(s-189)
        else
          if s<205 then
            if s<198 then
              if s<194 then
                if s<192 then
                  9289
                else
                  9372+84*(s-192)
              else
                if s<196 then
                  9541+86*(s-194)
                else
                  9714+88*(s-196)
            else
              if s<201 then
                if s<199 then
                  9891
                else
                  9981+91*(s-199)
              else
                if s<203 then
                  10164+93*(s-201)
                else
                  10351+95*(s-203)
          else
            if s<212 then
              if s<208 then
                if s<206 then
                  10542
                else
                  10639+98*(s-206)
              else
                if s<210 then
                  10836+100*(s-208)
                else
                  11037+102*(s-210)
            else
              if s<215 then
                if s<213 then
                  11242
                else
                  11346+105*(s-213)
              else
                if s<217 then
                  11557+107*(s-215)
                else
                  11772+109*(s-217)
  else
    if s<328 then
      if s<273 then
        if s<246 then
          if s<232 then
            if s<225 then
              if s<222 then
                if s<220 then
                  12123
                else
                  12183+61*(s-220)
              else
                12305+61*(s-222)
            else
              if s<228 then
                12489+62*(s-225)
              else
                12675+63*(s-228)
          else
            if s<239 then
              if s<235 then
                12927+64*(s-232)
              else
                if s<237 then
                  13119+64*(s-235)
                else
                  13248+65*(s-237)
            else
              if s<242 then
                if s<240 then
                  13378
                else
                  13443+66*(s-240)
              else
                if s<244 then
                  13575+66*(s-242)
                else
                  13707+67*(s-244)
        else
          if s<259 then
            if s<252 then
              if s<249 then
                13841+67*(s-246)
              else
                14043+68*(s-249)
            else
              if s<255 then
                14247+69*(s-252)
              else
                if s<257 then
                  14454+69*(s-255)
                else
                  14593+70*(s-257)
          else
            if s<266 then
              if s<262 then
                if s<260 then
                  14733
                else
                  14803+71*(s-260)
              else
                if s<264 then
                  14945+71*(s-262)
                else
                  15087+72*(s-264)
            else
              if s<269 then
                15231+72*(s-266)
              else
                15448+73*(s-269)
      else
        if s<300 then
          if s<286 then
            if s<279 then
              if s<276 then
                15741+74*(s-273)
              else
                15963+75*(s-276)
            else
              if s<282 then
                if s<280 then
                  16188
                else
                  16263+76*(s-280)
              else
                if s<284 then
                  16415+76*(s-282)
                else
                  16567+77*(s-284)
          else
            if s<293 then
              if s<289 then
                16721+77*(s-286)
              else
                16953+78*(s-289)
            else
              if s<296 then
                17266+79*(s-293)
              else
                17503+80*(s-296)
        else
          if s<314 then
            if s<307 then
              if s<303 then
                17823+81*(s-300)
              else
                if s<305 then
                  18066+81*(s-303)
                else
                  18229+82*(s-305)
            else
              if s<310 then
                if s<308 then
                  18393
                else
                  18475+83*(s-308)
              else
                if s<312 then
                  18641+83*(s-310)
                else
                  18807+84*(s-312)
          else
            if s<321 then
              if s<317 then
                18975+84*(s-314)
              else
                19228+85*(s-317)
            else
              if s<324 then
                19569+86*(s-321)
              else
                19827+87*(s-324)
    else
      if s<383 then
        if s<355 then
          if s<341 then
            if s<334 then
              if s<331 then
                20175+88*(s-328)
              else
                if s<332 then
                  20439
                else
                  20527+89*(s-332)
            else
              if s<337 then
                20705+89*(s-334)
              else
                20973+90*(s-337)
          else
            if s<348 then
              if s<344 then
                21334+91*(s-341)
              else
                21607+92*(s-344)
            else
              if s<351 then
                21975+93*(s-348)
              else
                if s<353 then
                  22254+93*(s-351)
                else
                  22441+94*(s-353)
        else
          if s<369 then
            if s<362 then
              if s<358 then
                if s<356 then
                  22629
                else
                  22723+95*(s-356)
              else
                if s<360 then
                  22913+95*(s-358)
                else
                  23103+96*(s-360)
            else
              if s<365 then
                23295+96*(s-362)
              else
                23584+97*(s-365)
          else
            if s<376 then
              if s<372 then
                23973+98*(s-369)
              else
                24267+99*(s-372)
            else
              if s<379 then
                24663+100*(s-376)
              else
                if s<381 then
                  24963+100*(s-379)
                else
                  25164+101*(s-381)
      else
        if s<410 then
          if s<396 then
            if s<389 then
              if s<386 then
                if s<384 then
                  25366
                else
                  25467+102*(s-384)
              else
                25671+102*(s-386)
            else
              if s<392 then
                25978+103*(s-389)
              else
                26287+104*(s-392)
          else
            if s<403 then
              if s<399 then
                26703+105*(s-396)
              else
                if s<401 then
                  27018+105*(s-399)
                else
                  27229+106*(s-401)
            else
              if s<406 then
                if s<404 then
                  27441
                else
                  27547+107*(s-404)
              else
                if s<408 then
                  27761+107*(s-406)
                else
                  27975+108*(s-408)
        else
          if s<424 then
            if s<417 then
              if s<413 then
                28191+108*(s-410)
              else
                28516+109*(s-413)
            else
              if s<420 then
                28953+110*(s-417)
              else
                29283+111*(s-420)
          else
            if s<431 then
              if s<427 then
                29727+112*(s-424)
              else
                if s<429 then
                  30063+112*(s-427)
                else
                  30288+113*(s-429)
            else
              if s<434 then
                if s<432 then
                  30514
                else
                  30627+114*(s-432)
              else
                if s<436 then
                  30855+114*(s-434)
                else
                  31083+115*(s-436)

private theorem slice_0 :
    FiniteBooleanRows.slice 438 32 (row 55 values) 0=true := by decide +kernel

private theorem slice_1 :
    FiniteBooleanRows.slice 438 32 (row 55 values) 1=true := by decide +kernel

private theorem slice_2 :
    FiniteBooleanRows.slice 438 32 (row 55 values) 2=true := by decide +kernel

private theorem slice_3 :
    FiniteBooleanRows.slice 438 32 (row 55 values) 3=true := by decide +kernel

private theorem slice_4 :
    FiniteBooleanRows.slice 438 32 (row 55 values) 4=true := by decide +kernel

private theorem slice_5 :
    FiniteBooleanRows.slice 438 32 (row 55 values) 5=true := by decide +kernel

private theorem slice_6 :
    FiniteBooleanRows.slice 438 32 (row 55 values) 6=true := by decide +kernel

private theorem slice_7 :
    FiniteBooleanRows.slice 438 32 (row 55 values) 7=true := by decide +kernel

private theorem slice_8 :
    FiniteBooleanRows.slice 438 32 (row 55 values) 8=true := by decide +kernel

private theorem slice_9 :
    FiniteBooleanRows.slice 438 32 (row 55 values) 9=true := by decide +kernel

private theorem slice_10 :
    FiniteBooleanRows.slice 438 32 (row 55 values) 10=true := by decide +kernel

private theorem slice_11 :
    FiniteBooleanRows.slice 438 32 (row 55 values) 11=true := by decide +kernel

private theorem slice_12 :
    FiniteBooleanRows.slice 438 32 (row 55 values) 12=true := by decide +kernel

private theorem slice_13 :
    FiniteBooleanRows.slice 438 32 (row 55 values) 13=true := by decide +kernel

private theorem rows : (List.range (order 55+1)).all (row 55 values)=true := by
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

theorem profile : Nonempty (Profile 55) :=
  profile_from_rows 55 values rows (by decide +kernel)

#print axioms profile

end Erdos556External.Even47ProfileData55
