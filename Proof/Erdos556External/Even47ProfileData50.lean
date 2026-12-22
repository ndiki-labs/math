module
import all Erdos556External.Even47ProfileWitness
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini. Private profile certificate for the half-length 50. -/
namespace Erdos556External.Even47ProfileData50

open Erdos556External.Even47Numerics
open Erdos556External.Even47ProfileWitness
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def values (s : Nat) : Nat :=
  if s<199 then
    if s<99 then
      if s<49 then
        if s<24 then
          if s<12 then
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
                if s<10 then
                  36
                else
                  45+10*(s-10)
          else
            if s<18 then
              if s<15 then
                if s<13 then
                  66
                else
                  78+13*(s-13)
              else
                if s<16 then
                  105
                else
                  120+16*(s-16)
            else
              if s<21 then
                if s<19 then
                  153
                else
                  171+19*(s-19)
              else
                if s<22 then
                  210
                else
                  231+22*(s-22)
        else
          if s<36 then
            if s<30 then
              if s<27 then
                if s<25 then
                  276
                else
                  300+25*(s-25)
              else
                if s<28 then
                  351
                else
                  378+28*(s-28)
            else
              if s<33 then
                if s<31 then
                  435
                else
                  465+31*(s-31)
              else
                if s<34 then
                  528
                else
                  561+34*(s-34)
          else
            if s<42 then
              if s<39 then
                if s<37 then
                  630
                else
                  666+37*(s-37)
              else
                if s<40 then
                  741
                else
                  780+40*(s-40)
            else
              if s<45 then
                if s<43 then
                  861
                else
                  903+43*(s-43)
              else
                if s<47 then
                  990+45*(s-45)
                else
                  1081+47*(s-47)
      else
        if s<74 then
          if s<61 then
            if s<55 then
              if s<52 then
                if s<50 then
                  1176
                else
                  1225+50*(s-50)
              else
                if s<53 then
                  1326
                else
                  1378+53*(s-53)
            else
              if s<58 then
                if s<56 then
                  1485
                else
                  1540+56*(s-56)
              else
                if s<59 then
                  1653
                else
                  1711+59*(s-59)
          else
            if s<67 then
              if s<64 then
                if s<62 then
                  1830
                else
                  1891+62*(s-62)
              else
                if s<65 then
                  2016
                else
                  2080+65*(s-65)
            else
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
          if s<86 then
            if s<80 then
              if s<77 then
                if s<75 then
                  2701
                else
                  2775+75*(s-75)
              else
                if s<78 then
                  2926
                else
                  3003+78*(s-78)
            else
              if s<83 then
                if s<81 then
                  3160
                else
                  3240+81*(s-81)
              else
                if s<84 then
                  3403
                else
                  3486+84*(s-84)
          else
            if s<92 then
              if s<89 then
                if s<87 then
                  3655
                else
                  3741+87*(s-87)
              else
                if s<90 then
                  3916
                else
                  4005+90*(s-90)
            else
              if s<95 then
                if s<93 then
                  4186
                else
                  4278+93*(s-93)
              else
                if s<97 then
                  4465+95*(s-95)
                else
                  4656+97*(s-97)
    else
      if s<149 then
        if s<124 then
          if s<111 then
            if s<105 then
              if s<102 then
                if s<100 then
                  4851
                else
                  4852+2*(s-100)
              else
                if s<103 then
                  4857
                else
                  4861+5*(s-103)
            else
              if s<108 then
                if s<106 then
                  4872
                else
                  4879+8*(s-106)
              else
                if s<109 then
                  4896
                else
                  4906+11*(s-109)
          else
            if s<117 then
              if s<114 then
                if s<112 then
                  4929
                else
                  4942+14*(s-112)
              else
                if s<115 then
                  4971
                else
                  4987+17*(s-115)
            else
              if s<120 then
                if s<118 then
                  5022
                else
                  5041+20*(s-118)
              else
                if s<122 then
                  5082+22*(s-120)
                else
                  5127+24*(s-122)
        else
          if s<136 then
            if s<130 then
              if s<127 then
                if s<125 then
                  5176
                else
                  5202+27*(s-125)
              else
                if s<128 then
                  5257
                else
                  5286+30*(s-128)
            else
              if s<133 then
                if s<131 then
                  5347
                else
                  5379+33*(s-131)
              else
                if s<134 then
                  5446
                else
                  5481+36*(s-134)
          else
            if s<142 then
              if s<139 then
                if s<137 then
                  5554
                else
                  5592+39*(s-137)
              else
                if s<140 then
                  5671
                else
                  5712+42*(s-140)
            else
              if s<145 then
                if s<143 then
                  5797
                else
                  5841+45*(s-143)
              else
                if s<147 then
                  5932+47*(s-145)
                else
                  6027+49*(s-147)
      else
        if s<174 then
          if s<161 then
            if s<155 then
              if s<152 then
                if s<150 then
                  6126
                else
                  6177+52*(s-150)
              else
                if s<153 then
                  6282
                else
                  6336+55*(s-153)
            else
              if s<158 then
                if s<156 then
                  6447
                else
                  6504+58*(s-156)
              else
                if s<159 then
                  6621
                else
                  6681+61*(s-159)
          else
            if s<167 then
              if s<164 then
                if s<162 then
                  6804
                else
                  6867+64*(s-162)
              else
                if s<165 then
                  6996
                else
                  7062+67*(s-165)
            else
              if s<170 then
                if s<168 then
                  7197
                else
                  7266+70*(s-168)
              else
                if s<172 then
                  7407+72*(s-170)
                else
                  7552+74*(s-172)
        else
          if s<186 then
            if s<180 then
              if s<177 then
                if s<175 then
                  7701
                else
                  7777+77*(s-175)
              else
                if s<178 then
                  7932
                else
                  8011+80*(s-178)
            else
              if s<183 then
                if s<181 then
                  8172
                else
                  8254+83*(s-181)
              else
                if s<184 then
                  8421
                else
                  8506+86*(s-184)
          else
            if s<192 then
              if s<189 then
                if s<187 then
                  8679
                else
                  8767+89*(s-187)
              else
                if s<190 then
                  8946
                else
                  9037+92*(s-190)
            else
              if s<195 then
                if s<193 then
                  9222
                else
                  9316+95*(s-193)
              else
                if s<197 then
                  9507+97*(s-195)
                else
                  9702+99*(s-197)
  else
    if s<298 then
      if s<248 then
        if s<223 then
          if s<211 then
            if s<205 then
              if s<202 then
                if s<200 then
                  10053
                else
                  10108+56*(s-200)
              else
                10220+56*(s-202)
            else
              if s<208 then
                10389+57*(s-205)
              else
                10560+58*(s-208)
          else
            if s<217 then
              if s<214 then
                if s<212 then
                  10734
                else
                  10792+59*(s-212)
              else
                10910+59*(s-214)
            else
              if s<220 then
                11088+60*(s-217)
              else
                11268+61*(s-220)
        else
          if s<235 then
            if s<229 then
              if s<226 then
                if s<224 then
                  11451
                else
                  11512+62*(s-224)
              else
                11636+62*(s-226)
            else
              if s<232 then
                11823+63*(s-229)
              else
                12012+64*(s-232)
          else
            if s<241 then
              if s<238 then
                if s<236 then
                  12204
                else
                  12268+65*(s-236)
              else
                12398+65*(s-238)
            else
              if s<244 then
                12594+66*(s-241)
              else
                12792+67*(s-244)
      else
        if s<273 then
          if s<260 then
            if s<254 then
              if s<251 then
                13060+68*(s-248)
              else
                if s<252 then
                  13264
                else
                  13332+69*(s-252)
            else
              if s<257 then
                13470+69*(s-254)
              else
                13678+70*(s-257)
          else
            if s<266 then
              if s<263 then
                13888+71*(s-260)
              else
                if s<264 then
                  14101
                else
                  14172+72*(s-264)
            else
              if s<269 then
                14316+72*(s-266)
              else
                if s<271 then
                  14533+80*(s-269)
                else
                  14709+97*(s-271)
        else
          if s<285 then
            if s<279 then
              if s<276 then
                14904+74*(s-273)
              else
                15126+75*(s-276)
            else
              if s<282 then
                if s<280 then
                  15351
                else
                  15426+76*(s-280)
              else
                15578+76*(s-282)
          else
            if s<291 then
              if s<288 then
                15807+77*(s-285)
              else
                16038+78*(s-288)
            else
              if s<294 then
                if s<292 then
                  16272
                else
                  16350+79*(s-292)
              else
                if s<296 then
                  16508+79*(s-294)
                else
                  16666+80*(s-296)
    else
      if s<348 then
        if s<323 then
          if s<310 then
            if s<304 then
              if s<301 then
                16826+80*(s-298)
              else
                17067+81*(s-301)
            else
              if s<307 then
                17310+82*(s-304)
              else
                if s<308 then
                  17556
                else
                  17638+83*(s-308)
          else
            if s<316 then
              if s<313 then
                17804+83*(s-310)
              else
                18054+84*(s-313)
            else
              if s<319 then
                18306+85*(s-316)
              else
                if s<321 then
                  18561+85*(s-319)
                else
                  18732+86*(s-321)
        else
          if s<335 then
            if s<329 then
              if s<326 then
                if s<324 then
                  18904
                else
                  18990+87*(s-324)
              else
                19164+87*(s-326)
            else
              if s<332 then
                19426+88*(s-329)
              else
                19690+89*(s-332)
          else
            if s<341 then
              if s<338 then
                if s<336 then
                  19957
                else
                  20046+90*(s-336)
              else
                20226+90*(s-338)
            else
              if s<344 then
                20497+91*(s-341)
              else
                20770+92*(s-344)
      else
        if s<373 then
          if s<360 then
            if s<354 then
              if s<351 then
                21138+93*(s-348)
              else
                if s<352 then
                  21417
                else
                  21510+94*(s-352)
            else
              if s<357 then
                21698+94*(s-354)
              else
                21981+95*(s-357)
          else
            if s<366 then
              if s<363 then
                22266+96*(s-360)
              else
                if s<364 then
                  22554
                else
                  22650+97*(s-364)
            else
              if s<369 then
                22844+97*(s-366)
              else
                23136+98*(s-369)
        else
          if s<385 then
            if s<379 then
              if s<376 then
                23529+99*(s-373)
              else
                23826+100*(s-376)
            else
              if s<382 then
                if s<380 then
                  24126
                else
                  24226+101*(s-380)
              else
                24428+101*(s-382)
          else
            if s<391 then
              if s<388 then
                24732+102*(s-385)
              else
                25038+103*(s-388)
            else
              if s<394 then
                if s<392 then
                  25347
                else
                  25450+104*(s-392)
              else
                if s<396 then
                  25658+104*(s-394)
                else
                  25866+105*(s-396)

private theorem slice_0 :
    FiniteBooleanRows.slice 398 32 (row 50 values) 0=true := by decide +kernel

private theorem slice_1 :
    FiniteBooleanRows.slice 398 32 (row 50 values) 1=true := by decide +kernel

private theorem slice_2 :
    FiniteBooleanRows.slice 398 32 (row 50 values) 2=true := by decide +kernel

private theorem slice_3 :
    FiniteBooleanRows.slice 398 32 (row 50 values) 3=true := by decide +kernel

private theorem slice_4 :
    FiniteBooleanRows.slice 398 32 (row 50 values) 4=true := by decide +kernel

private theorem slice_5 :
    FiniteBooleanRows.slice 398 32 (row 50 values) 5=true := by decide +kernel

private theorem slice_6 :
    FiniteBooleanRows.slice 398 32 (row 50 values) 6=true := by decide +kernel

private theorem slice_7 :
    FiniteBooleanRows.slice 398 32 (row 50 values) 7=true := by decide +kernel

private theorem slice_8 :
    FiniteBooleanRows.slice 398 32 (row 50 values) 8=true := by decide +kernel

private theorem slice_9 :
    FiniteBooleanRows.slice 398 32 (row 50 values) 9=true := by decide +kernel

private theorem slice_10 :
    FiniteBooleanRows.slice 398 32 (row 50 values) 10=true := by decide +kernel

private theorem slice_11 :
    FiniteBooleanRows.slice 398 32 (row 50 values) 11=true := by decide +kernel

private theorem slice_12 :
    FiniteBooleanRows.slice 398 32 (row 50 values) 12=true := by decide +kernel

private theorem rows : (List.range (order 50+1)).all (row 50 values)=true := by
  apply FiniteBooleanRows.of_slices (width := 32) (by decide)
  intro i within
  change i<13 at within
  have possible : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 := by omega
  rcases possible with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

theorem profile : Nonempty (Profile 50) :=
  profile_from_rows 50 values rows (by decide +kernel)

#print axioms profile

end Erdos556External.Even47ProfileData50
