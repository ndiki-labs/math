module
import all Erdos556External.Even47ProfileWitness
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini. Private profile certificate for the half-length 53. -/
namespace Erdos556External.Even47ProfileData53

open Erdos556External.Even47Numerics
open Erdos556External.Even47ProfileWitness
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def values (s : Nat) : Nat :=
  if s<211 then
    if s<105 then
      if s<52 then
        if s<26 then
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
            if s<19 then
              if s<16 then
                if s<14 then
                  78
                else
                  91+14*(s-14)
              else
                if s<17 then
                  120
                else
                  136+17*(s-17)
            else
              if s<22 then
                if s<20 then
                  171
                else
                  190+20*(s-20)
              else
                if s<24 then
                  231+22*(s-22)
                else
                  276+24*(s-24)
        else
          if s<39 then
            if s<32 then
              if s<29 then
                if s<27 then
                  325
                else
                  351+27*(s-27)
              else
                if s<30 then
                  406
                else
                  435+30*(s-30)
            else
              if s<35 then
                if s<33 then
                  496
                else
                  528+33*(s-33)
              else
                if s<37 then
                  595+35*(s-35)
                else
                  666+37*(s-37)
          else
            if s<45 then
              if s<42 then
                if s<40 then
                  741
                else
                  780+40*(s-40)
              else
                if s<43 then
                  861
                else
                  903+43*(s-43)
            else
              if s<48 then
                if s<46 then
                  990
                else
                  1035+46*(s-46)
              else
                if s<50 then
                  1128+48*(s-48)
                else
                  1225+50*(s-50)
      else
        if s<78 then
          if s<65 then
            if s<58 then
              if s<55 then
                if s<53 then
                  1326
                else
                  1378+53*(s-53)
              else
                if s<56 then
                  1485
                else
                  1540+56*(s-56)
            else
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
            if s<71 then
              if s<68 then
                if s<66 then
                  2080
                else
                  2145+66*(s-66)
              else
                if s<69 then
                  2278
                else
                  2346+69*(s-69)
            else
              if s<74 then
                if s<72 then
                  2485
                else
                  2556+72*(s-72)
              else
                if s<76 then
                  2701+74*(s-74)
                else
                  2850+76*(s-76)
        else
          if s<91 then
            if s<84 then
              if s<81 then
                if s<79 then
                  3003
                else
                  3081+79*(s-79)
              else
                if s<82 then
                  3240
                else
                  3321+82*(s-82)
            else
              if s<87 then
                if s<85 then
                  3486
                else
                  3570+85*(s-85)
              else
                if s<89 then
                  3741+87*(s-87)
                else
                  3916+89*(s-89)
          else
            if s<98 then
              if s<94 then
                if s<92 then
                  4095
                else
                  4186+92*(s-92)
              else
                if s<96 then
                  4371+94*(s-94)
                else
                  4560+96*(s-96)
            else
              if s<101 then
                if s<99 then
                  4753
                else
                  4851+99*(s-99)
              else
                if s<103 then
                  5050+101*(s-101)
                else
                  5253+103*(s-103)
    else
      if s<158 then
        if s<131 then
          if s<118 then
            if s<111 then
              if s<108 then
                if s<106 then
                  5460
                else
                  5461+2*(s-106)
              else
                if s<109 then
                  5466
                else
                  5470+5*(s-109)
            else
              if s<114 then
                if s<112 then
                  5481
                else
                  5488+8*(s-112)
              else
                if s<116 then
                  5505+10*(s-114)
                else
                  5526+12*(s-116)
          else
            if s<124 then
              if s<121 then
                if s<119 then
                  5551
                else
                  5565+15*(s-119)
              else
                if s<122 then
                  5596
                else
                  5613+18*(s-122)
            else
              if s<127 then
                if s<125 then
                  5650
                else
                  5670+21*(s-125)
              else
                if s<129 then
                  5713+23*(s-127)
                else
                  5760+25*(s-129)
        else
          if s<144 then
            if s<137 then
              if s<134 then
                if s<132 then
                  5811
                else
                  5838+28*(s-132)
              else
                if s<135 then
                  5895
                else
                  5925+31*(s-135)
            else
              if s<140 then
                if s<138 then
                  5988
                else
                  6021+34*(s-138)
              else
                if s<142 then
                  6090+36*(s-140)
                else
                  6163+38*(s-142)
          else
            if s<151 then
              if s<147 then
                if s<145 then
                  6240
                else
                  6280+41*(s-145)
              else
                if s<149 then
                  6363+43*(s-147)
                else
                  6450+45*(s-149)
            else
              if s<154 then
                if s<152 then
                  6541
                else
                  6588+48*(s-152)
              else
                if s<156 then
                  6685+50*(s-154)
                else
                  6786+52*(s-156)
      else
        if s<184 then
          if s<171 then
            if s<164 then
              if s<161 then
                if s<159 then
                  6891
                else
                  6945+55*(s-159)
              else
                if s<162 then
                  7056
                else
                  7113+58*(s-162)
            else
              if s<167 then
                if s<165 then
                  7230
                else
                  7290+61*(s-165)
              else
                if s<169 then
                  7413+63*(s-167)
                else
                  7540+65*(s-169)
          else
            if s<177 then
              if s<174 then
                if s<172 then
                  7671
                else
                  7738+68*(s-172)
              else
                if s<175 then
                  7875
                else
                  7945+71*(s-175)
            else
              if s<180 then
                if s<178 then
                  8088
                else
                  8161+74*(s-178)
              else
                if s<182 then
                  8310+76*(s-180)
                else
                  8463+78*(s-182)
        else
          if s<197 then
            if s<190 then
              if s<187 then
                if s<185 then
                  8620
                else
                  8700+81*(s-185)
              else
                if s<188 then
                  8863
                else
                  8946+84*(s-188)
            else
              if s<193 then
                if s<191 then
                  9115
                else
                  9201+87*(s-191)
              else
                if s<195 then
                  9376+89*(s-193)
                else
                  9555+91*(s-195)
          else
            if s<204 then
              if s<200 then
                if s<198 then
                  9738
                else
                  9831+94*(s-198)
              else
                if s<202 then
                  10020+96*(s-200)
                else
                  10213+98*(s-202)
            else
              if s<207 then
                if s<205 then
                  10410
                else
                  10510+101*(s-205)
              else
                if s<209 then
                  10713+103*(s-207)
                else
                  10920+105*(s-209)
  else
    if s<316 then
      if s<263 then
        if s<237 then
          if s<224 then
            if s<217 then
              if s<214 then
                if s<212 then
                  11271
                else
                  11329+59*(s-212)
              else
                11447+59*(s-214)
            else
              if s<220 then
                11625+60*(s-217)
              else
                11805+61*(s-220)
          else
            if s<230 then
              if s<227 then
                12049+62*(s-224)
              else
                if s<228 then
                  12235
                else
                  12297+63*(s-228)
            else
              if s<233 then
                12423+63*(s-230)
              else
                12613+64*(s-233)
        else
          if s<250 then
            if s<243 then
              if s<240 then
                12870+65*(s-237)
              else
                13065+66*(s-240)
            else
              if s<246 then
                if s<244 then
                  13263
                else
                  13329+67*(s-244)
              else
                if s<248 then
                  13463+67*(s-246)
                else
                  13597+68*(s-248)
          else
            if s<256 then
              if s<253 then
                13733+68*(s-250)
              else
                13938+69*(s-253)
            else
              if s<259 then
                14145+70*(s-256)
              else
                if s<261 then
                  14355+70*(s-259)
                else
                  14496+71*(s-261)
      else
        if s<289 then
          if s<276 then
            if s<269 then
              if s<266 then
                if s<264 then
                  14638
                else
                  14709+72*(s-264)
              else
                14853+72*(s-266)
            else
              if s<272 then
                15070+73*(s-269)
              else
                15289+74*(s-272)
          else
            if s<282 then
              if s<279 then
                15585+75*(s-276)
              else
                if s<280 then
                  15810
                else
                  15885+76*(s-280)
            else
              if s<285 then
                16037+76*(s-282)
              else
                16266+77*(s-285)
        else
          if s<302 then
            if s<295 then
              if s<292 then
                16575+78*(s-289)
              else
                16809+79*(s-292)
            else
              if s<298 then
                if s<296 then
                  17046
                else
                  17125+80*(s-296)
              else
                if s<300 then
                  17285+80*(s-298)
                else
                  17445+81*(s-300)
          else
            if s<309 then
              if s<305 then
                17607+81*(s-302)
              else
                17851+82*(s-305)
            else
              if s<312 then
                18180+83*(s-309)
              else
                18429+84*(s-312)
    else
      if s<369 then
        if s<342 then
          if s<329 then
            if s<322 then
              if s<319 then
                18765+85*(s-316)
              else
                if s<320 then
                  19020
                else
                  19105+86*(s-320)
            else
              if s<325 then
                19277+86*(s-322)
              else
                19536+87*(s-325)
          else
            if s<335 then
              if s<332 then
                19885+88*(s-329)
              else
                20149+89*(s-332)
            else
              if s<338 then
                if s<336 then
                  20416
                else
                  20505+90*(s-336)
              else
                if s<340 then
                  20685+90*(s-338)
                else
                  20865+91*(s-340)
        else
          if s<355 then
            if s<348 then
              if s<345 then
                21047+91*(s-342)
              else
                21321+92*(s-345)
            else
              if s<351 then
                21597+93*(s-348)
              else
                if s<353 then
                  21876+93*(s-351)
                else
                  22063+94*(s-353)
          else
            if s<362 then
              if s<358 then
                if s<356 then
                  22251
                else
                  22345+95*(s-356)
              else
                if s<360 then
                  22535+95*(s-358)
                else
                  22725+96*(s-360)
            else
              if s<365 then
                22917+96*(s-362)
              else
                23206+97*(s-365)
      else
        if s<395 then
          if s<382 then
            if s<375 then
              if s<372 then
                23595+98*(s-369)
              else
                23889+99*(s-372)
            else
              if s<378 then
                if s<376 then
                  24186
                else
                  24285+100*(s-376)
              else
                if s<380 then
                  24485+100*(s-378)
                else
                  24685+101*(s-380)
          else
            if s<388 then
              if s<385 then
                24887+101*(s-382)
              else
                25191+102*(s-385)
            else
              if s<391 then
                25497+103*(s-388)
              else
                if s<393 then
                  25806+103*(s-391)
                else
                  26013+104*(s-393)
        else
          if s<408 then
            if s<401 then
              if s<398 then
                if s<396 then
                  26221
                else
                  26325+105*(s-396)
              else
                26535+105*(s-398)
            else
              if s<404 then
                26851+106*(s-401)
              else
                27169+107*(s-404)
          else
            if s<415 then
              if s<411 then
                27597+108*(s-408)
              else
                if s<413 then
                  27921+108*(s-411)
                else
                  28138+109*(s-413)
            else
              if s<418 then
                if s<416 then
                  28356
                else
                  28465+110*(s-416)
              else
                if s<420 then
                  28685+110*(s-418)
                else
                  28905+111*(s-420)

private theorem slice_0 :
    FiniteBooleanRows.slice 422 32 (row 53 values) 0=true := by decide +kernel

private theorem slice_1 :
    FiniteBooleanRows.slice 422 32 (row 53 values) 1=true := by decide +kernel

private theorem slice_2 :
    FiniteBooleanRows.slice 422 32 (row 53 values) 2=true := by decide +kernel

private theorem slice_3 :
    FiniteBooleanRows.slice 422 32 (row 53 values) 3=true := by decide +kernel

private theorem slice_4 :
    FiniteBooleanRows.slice 422 32 (row 53 values) 4=true := by decide +kernel

private theorem slice_5 :
    FiniteBooleanRows.slice 422 32 (row 53 values) 5=true := by decide +kernel

private theorem slice_6 :
    FiniteBooleanRows.slice 422 32 (row 53 values) 6=true := by decide +kernel

private theorem slice_7 :
    FiniteBooleanRows.slice 422 32 (row 53 values) 7=true := by decide +kernel

private theorem slice_8 :
    FiniteBooleanRows.slice 422 32 (row 53 values) 8=true := by decide +kernel

private theorem slice_9 :
    FiniteBooleanRows.slice 422 32 (row 53 values) 9=true := by decide +kernel

private theorem slice_10 :
    FiniteBooleanRows.slice 422 32 (row 53 values) 10=true := by decide +kernel

private theorem slice_11 :
    FiniteBooleanRows.slice 422 32 (row 53 values) 11=true := by decide +kernel

private theorem slice_12 :
    FiniteBooleanRows.slice 422 32 (row 53 values) 12=true := by decide +kernel

private theorem slice_13 :
    FiniteBooleanRows.slice 422 32 (row 53 values) 13=true := by decide +kernel

private theorem rows : (List.range (order 53+1)).all (row 53 values)=true := by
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

theorem profile : Nonempty (Profile 53) :=
  profile_from_rows 53 values rows (by decide +kernel)

#print axioms profile

end Erdos556External.Even47ProfileData53
