module
import all Erdos556External.Even47ProfileWitness
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini. Private profile certificate for the half-length 47. -/
namespace Erdos556External.Even47ProfileData47

open Erdos556External.Even47Numerics
open Erdos556External.Even47ProfileWitness
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def values (s : Nat) : Nat :=
  if s<187 then
    if s<93 then
      if s<46 then
        if s<23 then
          if s<11 then
            if s<5 then
              if s<2 then
                0+0*(s-0)
              else
                if s<3 then
                  1
                else
                  3+3*(s-3)
            else
              if s<8 then
                if s<6 then
                  10
                else
                  15+6*(s-6)
              else
                if s<9 then
                  28
                else
                  36+9*(s-9)
          else
            if s<17 then
              if s<14 then
                if s<12 then
                  55
                else
                  66+12*(s-12)
              else
                if s<15 then
                  91
                else
                  105+15*(s-15)
            else
              if s<20 then
                if s<18 then
                  136
                else
                  153+18*(s-18)
              else
                if s<21 then
                  190
                else
                  210+21*(s-21)
        else
          if s<34 then
            if s<28 then
              if s<25 then
                253+23*(s-23)
              else
                if s<26 then
                  300
                else
                  325+26*(s-26)
            else
              if s<31 then
                if s<29 then
                  378
                else
                  406+29*(s-29)
              else
                if s<32 then
                  465
                else
                  496+32*(s-32)
          else
            if s<40 then
              if s<37 then
                if s<35 then
                  561
                else
                  595+35*(s-35)
              else
                if s<38 then
                  666
                else
                  703+38*(s-38)
            else
              if s<43 then
                if s<41 then
                  780
                else
                  820+41*(s-41)
              else
                if s<44 then
                  903
                else
                  946+44*(s-44)
      else
        if s<69 then
          if s<57 then
            if s<51 then
              if s<48 then
                1035+46*(s-46)
              else
                if s<49 then
                  1128
                else
                  1176+49*(s-49)
            else
              if s<54 then
                if s<52 then
                  1275
                else
                  1326+52*(s-52)
              else
                if s<55 then
                  1431
                else
                  1485+55*(s-55)
          else
            if s<63 then
              if s<60 then
                if s<58 then
                  1596
                else
                  1653+58*(s-58)
              else
                if s<61 then
                  1770
                else
                  1830+61*(s-61)
            else
              if s<66 then
                if s<64 then
                  1953
                else
                  2016+64*(s-64)
              else
                if s<67 then
                  2145
                else
                  2211+67*(s-67)
        else
          if s<81 then
            if s<75 then
              if s<72 then
                if s<70 then
                  2346
                else
                  2415+70*(s-70)
              else
                if s<73 then
                  2556
                else
                  2628+73*(s-73)
            else
              if s<78 then
                if s<76 then
                  2775
                else
                  2850+76*(s-76)
              else
                if s<79 then
                  3003
                else
                  3081+79*(s-79)
          else
            if s<87 then
              if s<84 then
                if s<82 then
                  3240
                else
                  3321+82*(s-82)
              else
                if s<85 then
                  3486
                else
                  3570+85*(s-85)
            else
              if s<90 then
                if s<88 then
                  3741
                else
                  3828+88*(s-88)
              else
                if s<91 then
                  4005
                else
                  4095+91*(s-91)
    else
      if s<140 then
        if s<116 then
          if s<104 then
            if s<98 then
              if s<95 then
                4278+1*(s-93)
              else
                if s<96 then
                  4281
                else
                  4284+4*(s-96)
            else
              if s<101 then
                if s<99 then
                  4293
                else
                  4299+7*(s-99)
              else
                if s<102 then
                  4314
                else
                  4323+10*(s-102)
          else
            if s<110 then
              if s<107 then
                if s<105 then
                  4344
                else
                  4356+13*(s-105)
              else
                if s<108 then
                  4383
                else
                  4398+16*(s-108)
            else
              if s<113 then
                if s<111 then
                  4431
                else
                  4449+19*(s-111)
              else
                if s<114 then
                  4488
                else
                  4509+22*(s-114)
        else
          if s<128 then
            if s<122 then
              if s<119 then
                if s<117 then
                  4554
                else
                  4578+25*(s-117)
              else
                if s<120 then
                  4629
                else
                  4656+28*(s-120)
            else
              if s<125 then
                if s<123 then
                  4713
                else
                  4743+31*(s-123)
              else
                if s<126 then
                  4806
                else
                  4839+34*(s-126)
          else
            if s<134 then
              if s<131 then
                if s<129 then
                  4908
                else
                  4944+37*(s-129)
              else
                if s<132 then
                  5019
                else
                  5058+40*(s-132)
            else
              if s<137 then
                if s<135 then
                  5139
                else
                  5181+43*(s-135)
              else
                if s<138 then
                  5268
                else
                  5313+46*(s-138)
      else
        if s<163 then
          if s<151 then
            if s<145 then
              if s<142 then
                5406+48*(s-140)
              else
                if s<143 then
                  5503
                else
                  5553+51*(s-143)
            else
              if s<148 then
                if s<146 then
                  5656
                else
                  5709+54*(s-146)
              else
                if s<149 then
                  5818
                else
                  5874+57*(s-149)
          else
            if s<157 then
              if s<154 then
                if s<152 then
                  5989
                else
                  6048+60*(s-152)
              else
                if s<155 then
                  6169
                else
                  6231+63*(s-155)
            else
              if s<160 then
                if s<158 then
                  6358
                else
                  6423+66*(s-158)
              else
                if s<161 then
                  6556
                else
                  6624+69*(s-161)
        else
          if s<175 then
            if s<169 then
              if s<166 then
                if s<164 then
                  6763
                else
                  6834+72*(s-164)
              else
                if s<167 then
                  6979
                else
                  7053+75*(s-167)
            else
              if s<172 then
                if s<170 then
                  7204
                else
                  7281+78*(s-170)
              else
                if s<173 then
                  7438
                else
                  7518+81*(s-173)
          else
            if s<181 then
              if s<178 then
                if s<176 then
                  7681
                else
                  7764+84*(s-176)
              else
                if s<179 then
                  7933
                else
                  8019+87*(s-179)
            else
              if s<184 then
                if s<182 then
                  8194
                else
                  8283+90*(s-182)
              else
                if s<185 then
                  8464
                else
                  8556+93*(s-185)
  else
    if s<280 then
      if s<233 then
        if s<210 then
          if s<198 then
            if s<192 then
              if s<189 then
                8907+52*(s-187)
              else
                9012+53*(s-189)
            else
              if s<195 then
                9171+54*(s-192)
              else
                if s<196 then
                  9333
                else
                  9387+55*(s-196)
          else
            if s<204 then
              if s<201 then
                9497+55*(s-198)
              else
                9663+56*(s-201)
            else
              if s<207 then
                9831+57*(s-204)
              else
                if s<208 then
                  10002
                else
                  10059+58*(s-208)
        else
          if s<221 then
            if s<215 then
              if s<212 then
                10175+58*(s-210)
              else
                10291+59*(s-212)
            else
              if s<218 then
                if s<216 then
                  10468
                else
                  10527+60*(s-216)
              else
                10647+60*(s-218)
          else
            if s<227 then
              if s<224 then
                10828+61*(s-221)
              else
                11011+62*(s-224)
            else
              if s<230 then
                if s<228 then
                  11197
                else
                  11259+63*(s-228)
              else
                11385+63*(s-230)
      else
        if s<256 then
          if s<244 then
            if s<238 then
              if s<235 then
                11575+64*(s-233)
              else
                if s<236 then
                  11703
                else
                  11767+65*(s-236)
            else
              if s<241 then
                11897+65*(s-238)
              else
                12093+66*(s-241)
          else
            if s<250 then
              if s<247 then
                12291+67*(s-244)
              else
                if s<248 then
                  12492
                else
                  12562+86*(s-248)
            else
              if s<253 then
                if s<251 then
                  12735
                else
                  12823+89*(s-251)
              else
                if s<254 then
                  13002
                else
                  13093+92*(s-254)
        else
          if s<268 then
            if s<262 then
              if s<259 then
                13254+70*(s-256)
              else
                if s<260 then
                  13464
                else
                  13534+71*(s-260)
            else
              if s<265 then
                13676+71*(s-262)
              else
                13890+72*(s-265)
          else
            if s<274 then
              if s<271 then
                14106+73*(s-268)
              else
                if s<272 then
                  14325
                else
                  14398+74*(s-272)
            else
              if s<277 then
                14546+74*(s-274)
              else
                14769+75*(s-277)
    else
      if s<327 then
        if s<303 then
          if s<291 then
            if s<285 then
              14994+76*(s-280)
            else
              if s<288 then
                15375+77*(s-285)
              else
                15606+78*(s-288)
          else
            if s<297 then
              if s<294 then
                if s<292 then
                  15840
                else
                  15918+79*(s-292)
              else
                16076+79*(s-294)
            else
              if s<300 then
                16314+80*(s-297)
              else
                16554+81*(s-300)
        else
          if s<315 then
            if s<309 then
              if s<306 then
                if s<304 then
                  16797
                else
                  16878+82*(s-304)
              else
                17042+82*(s-306)
            else
              if s<312 then
                17289+83*(s-309)
              else
                17538+84*(s-312)
          else
            if s<321 then
              if s<318 then
                if s<316 then
                  17790
                else
                  17874+85*(s-316)
              else
                18044+85*(s-318)
            else
              if s<324 then
                18300+86*(s-321)
              else
                18558+87*(s-324)
      else
        if s<350 then
          if s<338 then
            if s<332 then
              if s<329 then
                18819+87*(s-327)
              else
                18994+88*(s-329)
            else
              if s<335 then
                19258+89*(s-332)
              else
                if s<336 then
                  19525
                else
                  19614+90*(s-336)
          else
            if s<344 then
              if s<341 then
                19794+90*(s-338)
              else
                20065+91*(s-341)
            else
              if s<347 then
                20338+92*(s-344)
              else
                if s<348 then
                  20614
                else
                  20706+93*(s-348)
        else
          if s<362 then
            if s<356 then
              if s<353 then
                20892+93*(s-350)
              else
                21172+94*(s-353)
            else
              if s<359 then
                21454+95*(s-356)
              else
                if s<360 then
                  21739
                else
                  21834+96*(s-360)
          else
            if s<368 then
              if s<365 then
                22026+96*(s-362)
              else
                22315+97*(s-365)
            else
              if s<371 then
                22606+98*(s-368)
              else
                if s<372 then
                  22900
                else
                  22998+99*(s-372)

private theorem slice_0 :
    FiniteBooleanRows.slice 374 32 (row 47 values) 0=true := by decide +kernel

private theorem slice_1 :
    FiniteBooleanRows.slice 374 32 (row 47 values) 1=true := by decide +kernel

private theorem slice_2 :
    FiniteBooleanRows.slice 374 32 (row 47 values) 2=true := by decide +kernel

private theorem slice_3 :
    FiniteBooleanRows.slice 374 32 (row 47 values) 3=true := by decide +kernel

private theorem slice_4 :
    FiniteBooleanRows.slice 374 32 (row 47 values) 4=true := by decide +kernel

private theorem slice_5 :
    FiniteBooleanRows.slice 374 32 (row 47 values) 5=true := by decide +kernel

private theorem slice_6 :
    FiniteBooleanRows.slice 374 32 (row 47 values) 6=true := by decide +kernel

private theorem slice_7 :
    FiniteBooleanRows.slice 374 32 (row 47 values) 7=true := by decide +kernel

private theorem slice_8 :
    FiniteBooleanRows.slice 374 32 (row 47 values) 8=true := by decide +kernel

private theorem slice_9 :
    FiniteBooleanRows.slice 374 32 (row 47 values) 9=true := by decide +kernel

private theorem slice_10 :
    FiniteBooleanRows.slice 374 32 (row 47 values) 10=true := by decide +kernel

private theorem slice_11 :
    FiniteBooleanRows.slice 374 32 (row 47 values) 11=true := by decide +kernel

private theorem rows : (List.range (order 47+1)).all (row 47 values)=true := by
  apply FiniteBooleanRows.of_slices (width := 32) (by decide)
  intro i within
  change i<12 at within
  have possible : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 := by omega
  rcases possible with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

theorem profile : Nonempty (Profile 47) :=
  profile_from_rows 47 values rows (by decide +kernel)

#print axioms profile

end Erdos556External.Even47ProfileData47
